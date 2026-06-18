// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// Merges the two PoC circuits into one credential presentation, exactly as the
// production mdoc_zk.cc pipeline does, but with the *hidden issuer* twist:
//
//   - signature circuit (Fp256): the credential is ECDSA-signed by an issuer
//     drawn from an accepted set of 3, without revealing which (issuer-list).
//   - hash circuit (GF2_128):     the credential is not expired and opens the
//     requested attribute.
//
// The two circuits are bound together by a MAC over the shared values
// (e, dpkx, dpky): the verifier samples a key half `a_v` from the post-commit
// transcript, the prover computes MACs of those shared values and places the
// SAME mac tags into both circuits' public inputs. Because both circuits are
// constrained to MAC the same values under the same a_v, two proofs carrying
// identical mac tags can only have come from one credential. This is the whole
// merge: same e/dpkx/dpky on both sides.
//
// Unlike mdoc_zk.cc, the MAC wire positions are tracked by DenseFiller offset
// (sig_mac_idx / hash_mac_idx) rather than the hardcoded "magic constant"
// indices, so the layout stays legible if either circuit's public interface
// changes.

#include <malloc.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include <chrono>
#include <cstddef>
#include <memory>
#include <vector>

#include "algebra/convolution.h"
#include "algebra/fp2.h"
#include "algebra/reed_solomon.h"
#include "arrays/dense.h"
#include "circuits/compiler/circuit_dump.h"
#include "circuits/compiler/compiler.h"
#include "circuits/logic/bit_plucker.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/logic.h"
#include "circuits/mac/mac_circuit.h"
#include "circuits/mac/mac_reference.h"
#include "circuits/mac/mac_witness.h"
#include "circuits/mdoc/mdoc_examples.h"
#include "circuits/mdoc/mdoc_hash.h"
#include "circuits/mdoc/mdoc_signature.h"
#include "circuits/mdoc/mdoc_test_attributes.h"
#include "circuits/mdoc/mdoc_witness.h"
#include "circuits/mdoc/mdoc_zk.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "gf2k/lch14_reed_solomon.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "util/log.h"
#include "util/panic.h"
#include "util/readbuffer.h"
#include "zk/zk_proof.h"
#include "zk/zk_prover.h"
#include "zk/zk_verifier.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

using Elt = Fp256Base::Elt;
using f_128 = GF2_128<>;
using gf2k = f_128::Elt;

// Sig proof runs over Fp256 with the Fp2-extension Reed-Solomon (matches
// mdoc_zk.cc); hash proof runs over the binary field GF2_128 with LCH14.
using f2_p256 = Fp2<Fp256Base>;
using Elt2 = f2_p256::Elt;
using FftExtConvolutionFactory = FFTExtConvolutionFactory<Fp256Base, f2_p256>;
using RSFactory_b = ReedSolomonFactory<Fp256Base, FftExtConvolutionFactory>;
using RSFactory = LCH14ReedSolomonFactory<f_128>;

// Root of unity for the Fp256^2 extension field (from mdoc_zk.cc).
static const char kRootX[] =
    "11264922414641028187350045760969025837301884043048940872922371417158266468"
    "0802";
static const char kRootY[] =
    "84087994358540907695740461427818660560182168997182378749313018254450460212"
    "908";

// Reads a field from /proc/self/status in MB. "VmRSS:" = current resident set,
// "VmHWM:" = peak resident set so far (monotonic high-water mark).
long mem_mb(const char* field) {
  FILE* f = fopen("/proc/self/status", "r");
  if (!f) return -1;
  char line[256];
  long kb = -1;
  size_t n = strlen(field);
  while (fgets(line, sizeof(line), f)) {
    if (strncmp(line, field, n) == 0) {
      sscanf(line + n, "%ld", &kb);
      break;
    }
  }
  fclose(f);
  return kb / 1024;
}

void log_rss(const char* tag) {
  log(INFO, "[RSS] %-22s rss=%ld MB peak=%ld MB", tag, mem_mb("VmRSS:"),
      mem_mb("VmHWM:"));
}

constexpr size_t kNumIssuers = 3;
constexpr size_t kTranscriptVersion = 7;
constexpr size_t kMdocVersion = 7;

// Ligero parameters (version 7).
constexpr size_t kRate = kLigeroRatev7;
constexpr size_t kNreq = kLigeroNreqv7;

// ===== MAC helpers (ported verbatim from mdoc_zk.cc) =========================
// MAC tags of the common values, computed over their byte encodings.
void compute_macs(size_t len, const Elt x[], gf2k gmacs[/* 2*len */],
                  const gf2k ap[/* 2*len */], gf2k av) {
  check(f_128::kBits * 2 >= Fp256Base::kBits, "Mac is not large enough");
  MACReference<f_128> mac_ref;
  uint8_t buf[Fp256Base::kBytes];
  for (size_t i = 0; i < len; ++i) {
    p256_base.to_bytes_field(buf, x[i]);
    mac_ref.compute(&gmacs[2 * i], av, &ap[i * 2], buf);
  }
}

// Writes one mac tag into both witnesses: sig stores it bit-by-bit (Fp256),
// hash stores it as a single GF2_128 element.
void update_mac_in_dense(Dense<Fp256Base>& W_sig, Dense<f_128>& W_hash,
                         size_t& si, size_t& hi, const gf2k mac) {
  for (size_t j = 0; j < f_128::kBits; ++j) {
    W_sig.v_[si++] = mac[j] ? p256_base.one() : p256_base.zero();
  }
  W_hash.v_[hi++] = mac;
}

// Overwrites the 6 mac tags + a_v in both witnesses, starting at the tracked
// mac wire offsets.
void update_macs(Dense<Fp256Base>& W_sig, Dense<f_128>& W_hash, size_t si,
                 size_t hi, const gf2k macs[/* 6 */], gf2k av) {
  for (size_t mi = 0; mi < 6; ++mi) {
    update_mac_in_dense(W_sig, W_hash, si, hi, macs[mi]);
  }
  update_mac_in_dense(W_sig, W_hash, si, hi, av);
}

// The verifier's MAC key half, derived from the post-commit transcript.
gf2k generate_mac_key(Transcript& t) {
  f_128 gf;
  uint8_t buf[f_128::kBytes];
  t.bytes(buf, f_128::kBytes);
  return gf.of_bytes_field(buf).value();
}

// ===== Circuit builders ======================================================
// Signature circuit: ECDSA over a hidden issuer drawn from a public list, plus
// MACs of (e, dpkx, dpky). pkX/pkY are private (the hidden issuer).
std::unique_ptr<Circuit<Fp256Base>> build_sig_circuit() {
  using CompilerBackend = CompilerBackend<Fp256Base>;
  using LogicCircuit = Logic<Fp256Base, CompilerBackend>;
  using EltW = LogicCircuit::EltW;
  using v128 = LogicCircuit::v128;
  using MdocSig = MdocSignature<LogicCircuit, Fp256Base, P256>;
  QuadCircuit<Fp256Base> Q(p256_base);
  const CompilerBackend cbk(&Q);
  const LogicCircuit lc(&cbk, p256_base);
  MdocSig mdoc_s(lc, p256, n256_order);

  // public: transcript hash, 6 mac tags + a_v, accepted issuer list.
  EltW htr = lc.eltw_input();
  v128 mac[7];
  for (size_t i = 0; i < 7; ++i) mac[i] = lc.vinput<128>();
  EltW xlist[kNumIssuers], ylist[kNumIssuers];
  for (size_t i = 0; i < kNumIssuers; ++i) xlist[i] = lc.eltw_input();
  for (size_t i = 0; i < kNumIssuers; ++i) ylist[i] = lc.eltw_input();

  // private: the actual issuer key + signature witness.
  Q.private_input();
  EltW pkX = lc.eltw_input(), pkY = lc.eltw_input();
  auto w = std::make_unique<MdocSig::Witness>();
  w->input(lc);

  mdoc_s.assert_signatures_with_issuer_list(htr, &mac[0], &mac[2], &mac[4],
                                            mac[6], xlist, ylist, kNumIssuers,
                                            pkX, pkY, *w);
  auto circ = Q.mkcircuit(/*nc=*/1);
  dump_info("merged sig", Q);
  return circ;
}

// Hash circuit: validFrom <= now <= validUntil + attribute opening, plus MACs
// of the same (e, dpkx, dpky) under the same a_v.
std::unique_ptr<Circuit<f_128>> build_hash_circuit(const f_128& Fs,
                                                   size_t num_attrs) {
  using CompilerBackend = CompilerBackend<f_128>;
  using LogicCircuit = Logic<f_128, CompilerBackend>;
  using v8 = LogicCircuit::v8;
  using v256 = LogicCircuit::v256;
  using MdocHash = MdocHash<LogicCircuit, f_128>;
  using MacBitPlucker = BitPlucker<LogicCircuit, kMACPluckerBits>;
  using MAC = MACGF2<CompilerBackend, MacBitPlucker>;
  using MACWitness = typename MAC::Witness;
  using MACTag = MAC::v128;

  QuadCircuit<f_128> Q(Fs);
  const CompilerBackend cbk(&Q);
  const LogicCircuit lc(&cbk, Fs);
  MAC mac_check(lc);

  std::vector<MdocHash::OpenedAttribute> oa(num_attrs);
  MdocHash mdoc_h(lc);
  for (size_t ai = 0; ai < num_attrs; ++ai) oa[ai].input(lc);
  v8 now[20];
  for (size_t i = 0; i < 20; ++i) now[i] = lc.template vinput<8>();
  MACTag mac[7];
  for (size_t i = 0; i < 7; ++i) mac[i] = lc.eltw_input();

  Q.private_input();
  v256 e = lc.template vinput<256>();
  v256 dpkx = lc.template vinput<256>();
  v256 dpky = lc.template vinput<256>();
  auto w = std::make_unique<MdocHash::Witness>(num_attrs);
  w->input(lc);

  Q.begin_full_field();
  MACWitness macw[3];
  for (size_t i = 0; i < 3; ++i) macw[i].input(lc);

  mdoc_h.assert_valid_hash_mdoc(oa.data(), now, e, dpkx, dpky, *w);
  MACTag a_v = mac[6];
  mac_check.verify_mac(&mac[0], a_v, e, macw[0]);
  mac_check.verify_mac(&mac[2], a_v, dpkx, macw[1]);
  mac_check.verify_mac(&mac[4], a_v, dpky, macw[2]);

  auto circ = Q.mkcircuit(/*nc=*/1);
  dump_info("merged hash", Q);
  return circ;
}

// Drives the merged prove+verify for one credential per circuit. When
// sig_idx == hash_idx the presentation is honest; when they differ it models an
// attacker stitching a signature from one credential onto the hash of another,
// which the MAC binding must reject. Returns true iff both proofs verify.
bool run_merged(size_t sig_idx, size_t hash_idx) {
  using MdocHW = MdocHashWitness<P256, f_128>;
  using MdocSW = MdocSignatureWitness<P256, Fp256Scalar>;
  const f_128 Fs;
  set_log_level(INFO);

  log_rss("baseline");
  std::vector<RequestedAttribute> attrs = {test::age_over_18};
  auto c_sig = build_sig_circuit();
  auto c_hash = build_hash_circuit(Fs, attrs.size());
  log_rss("circuits resident");
  // Return freed compile scratch to the OS to reveal the live circuit size
  // (a production verifier parses circuits from bytes and never allocates it).
  malloc_trim(0);
  log_rss("circuits (trimmed)");

  // ---- witnesses (one credential each) -------------------------------------
  const MdocTests& sig_t = mdoc_tests[sig_idx];
  const MdocTests& hash_t = mdoc_tests[hash_idx];
  Elt pkX = p256_base.of_string(sig_t.pkx);
  Elt pkY = p256_base.of_string(sig_t.pky);

  auto hw = std::make_unique<MdocHW>(attrs.size(), p256, Fs);
  auto sw = std::make_unique<MdocSW>(p256, p256_scalar, Fs);
  auto t_wit = std::chrono::steady_clock::now();
  check(hw->compute_witness(hash_t.mdoc, hash_t.mdoc_size, hash_t.transcript,
                            hash_t.transcript_size, attrs.data(), attrs.size(),
                            kMdocVersion) == MDOC_PROVER_SUCCESS,
        "hash witness");
  check(sw->compute_witness(pkX, pkY, sig_t.mdoc, sig_t.mdoc_size,
                            sig_t.transcript,
                            sig_t.transcript_size) == MDOC_PROVER_SUCCESS,
        "sig witness");
  log(INFO,
      "[BENCH-MERGE] witness_gen %.1f ms | sig: in=%zu pub=%zu | hash: in=%zu "
      "pub=%zu",
      std::chrono::duration<double, std::milli>(
          std::chrono::steady_clock::now() - t_wit)
          .count(),
      c_sig->ninputs, c_sig->npub_in, c_hash->ninputs, c_hash->npub_in);

  // Accepted issuer set of 3, guaranteed to contain the (honest) signer.
  Elt issuerX[kNumIssuers], issuerY[kNumIssuers];
  for (size_t i = 0; i < kNumIssuers; ++i) {
    issuerX[i] = p256_base.of_string(kIssuerPKX[i]);
    issuerY[i] = p256_base.of_string(kIssuerPKY[i]);
  }

  // ---- fill witnesses with mac slots zeroed (filled after the challenge) ----
  auto W_sig = Dense<Fp256Base>(1, c_sig->ninputs);
  auto W_hash = Dense<f_128>(1, c_hash->ninputs);
  DenseFiller<Fp256Base> fs(W_sig);
  DenseFiller<f_128> fh(W_hash);

  // hash public: one, attribute(s), now, [mac block].
  fh.push_back(Fs.one());
  for (auto& a : attrs) fill_attribute(fh, a, Fs, kMdocVersion);
  fill_bit_string(fh, hash_t.now, 20, 20, Fs);
  size_t hash_mac_idx = fh.size();
  // Over GF2_128 a mac tag is one field element (no bit expansion).
  for (size_t i = 0; i < 7; ++i) fh.push_back(Fs.zero());

  // sig public: one, htr (transcript hash), [mac block], issuer list.
  fs.push_back(p256_base.one());
  fs.push_back(sw->e2_);
  size_t sig_mac_idx = fs.size();
  // Over Fp256 a gf2k mac tag is carried bit-by-bit (matches vinput<128>).
  for (size_t i = 0; i < 7; ++i) fill_gf2k<f_128, Fp256Base>(Fs.zero(), fs,
                                                             p256_base);
  for (size_t i = 0; i < kNumIssuers; ++i) fs.push_back(issuerX[i]);
  for (size_t i = 0; i < kNumIssuers; ++i) fs.push_back(issuerY[i]);

  // ---- private witnesses + MAC key halves ----------------------------------
  // Common values that bind the two circuits, taken from the hash credential.
  Elt common[3] = {hw->e_, hw->dpkx_, hw->dpky_};
  gf2k ap[6];
  MacGF2Witness hash_macw[3];
  MACReference<f_128> mac_ref;
  SecureRandomEngine rng;
  mac_ref.sample(ap, 6, &rng);

  uint8_t buf[Fp256Base::kBytes];
  for (size_t i = 0; i < 3; ++i) {
    p256_base.to_bytes_field(buf, common[i]);
    sw->macs_[i].compute_witness(&ap[2 * i], buf);  // sig-side MAC witness
    hash_macw[i].compute_witness(&ap[2 * i]);        // hash-side MAC witness
    fill_bit_string(fh, buf, 32, 32, Fs);            // private e/dpkx/dpky
  }
  hw->fill_witness(fh, kMdocVersion);
  for (auto& m : hash_macw) m.fill_witness(fh);

  fs.push_back(pkX);
  fs.push_back(pkY);
  sw->fill_witness(fs);

  // ---- prove: commit both, derive a_v, place matching macs, prove both -----
  Transcript tp(sig_t.transcript, sig_t.transcript_size, kTranscriptVersion);
  const f2_p256 p256_2(p256_base);
  const Elt2 omega = p256_2.of_string(kRootX, kRootY);
  const FftExtConvolutionFactory fft_b(p256_base, p256_2, omega, 1ull << 31);
  const RSFactory_b rsf_b(fft_b, p256_base);
  const RSFactory rsf_h(Fs);

  // The proofs (and the mac tags) outlive the provers; the provers hold the
  // large transient proving state and are scoped so it is released before we
  // measure / run the verifier.
  ZkProof<f_128> h_zk(*c_hash, kRate, kNreq);
  ZkProof<Fp256Base> s_zk(*c_sig, kRate, kNreq);
  gf2k av, macs[6];
  bool hp, sp;
  {
    ZkProver<f_128, RSFactory> hash_p(*c_hash, Fs, rsf_h);
    ZkProver<Fp256Base, RSFactory_b> sig_p(*c_sig, p256_base, rsf_b);

    log_rss("before commit");
    hash_p.commit(h_zk, W_hash, tp, rng);
    sig_p.commit(s_zk, W_sig, tp, rng);
    log_rss("after commit");

    av = generate_mac_key(tp);
    compute_macs(3, common, macs, ap, av);
    update_macs(W_sig, W_hash, sig_mac_idx, hash_mac_idx, macs, av);

    hp = hash_p.prove(h_zk, W_hash, tp);
    sp = sig_p.prove(s_zk, W_sig, tp);
    log_rss("after prove (provers live)");
  }
  malloc_trim(0);
  log_rss("after prove (provers freed)");
  if (!hp || !sp) {
    log(INFO, "merge: prover rejected (hash=%d sig=%d)", hp, sp);
    return false;
  }
  // Proof on the wire = 6 mac tags + hash proof + sig proof (see mdoc_zk.cc).
  size_t macs_bytes = 6 * f_128::kBytes;
  log(INFO,
      "[BENCH-MERGE] proof bytes: hash=%zu sig=%zu macs=%zu total=%zu",
      h_zk.size(), s_zk.size(), macs_bytes,
      h_zk.size() + s_zk.size() + macs_bytes);

  // ---- verify: re-derive a_v from the same transcript, check both ----------
  Transcript tv(sig_t.transcript, sig_t.transcript_size, kTranscriptVersion);
  ZkVerifier<f_128, RSFactory> hash_v(*c_hash, rsf_h, kRate, kNreq, Fs);
  ZkVerifier<Fp256Base, RSFactory_b> sig_v(*c_sig, rsf_b, kRate, kNreq,
                                           p256_base);
  log_rss("before verify");
  hash_v.recv_commitment(h_zk, tv);
  sig_v.recv_commitment(s_zk, tv);
  gf2k av_v = generate_mac_key(tv);

  // Public inputs the verifier reconstructs, with the proven mac tags + a_v.
  auto pub_hash = Dense<f_128>(1, c_hash->npub_in);
  auto pub_sig = Dense<Fp256Base>(1, c_sig->npub_in);
  DenseFiller<f_128> pfh(pub_hash);
  DenseFiller<Fp256Base> pfs(pub_sig);

  pfh.push_back(Fs.one());
  for (auto& a : attrs) fill_attribute(pfh, a, Fs, kMdocVersion);
  fill_bit_string(pfh, hash_t.now, 20, 20, Fs);
  for (size_t i = 0; i < 6; ++i) pfh.push_back(macs[i]);
  pfh.push_back(av_v);

  pfs.push_back(p256_base.one());
  pfs.push_back(sw->e2_);
  for (size_t i = 0; i < 6; ++i)
    fill_gf2k<f_128, Fp256Base>(macs[i], pfs, p256_base);
  fill_gf2k<f_128, Fp256Base>(av_v, pfs, p256_base);
  for (size_t i = 0; i < kNumIssuers; ++i) pfs.push_back(issuerX[i]);
  for (size_t i = 0; i < kNumIssuers; ++i) pfs.push_back(issuerY[i]);

  bool hv = hash_v.verify(h_zk, pub_hash, tv);
  bool sv = sig_v.verify(s_zk, pub_sig, tv);
  log_rss("after verify");
  log(INFO, "merge: verifier hash=%d sig=%d", hv, sv);
  return hv && sv;
}

// Measures prover and (isolated) verifier memory for the signature circuit
// ALONE -- ECDSA + hidden issuer, no partner circuit. The prover is scoped so
// its state is released before the verifier runs, so the verifier RSS reflects
// only what verification needs (circuit + proof + its own working set).
void profile_sig() {
  using MdocSW = MdocSignatureWitness<P256, Fp256Scalar>;
  const f_128 Fs;
  set_log_level(INFO);
  log(INFO, "===== independent SIGNATURE circuit (Fp256) =====");

  auto c = build_sig_circuit();
  malloc_trim(0);
  log_rss("sig: circuit resident");

  const MdocTests& t = mdoc_tests[2];
  Elt pkX = p256_base.of_string(t.pkx), pkY = p256_base.of_string(t.pky);
  auto sw = std::make_unique<MdocSW>(p256, p256_scalar, Fs);
  check(sw->compute_witness(pkX, pkY, t.mdoc, t.mdoc_size, t.transcript,
                            t.transcript_size) == MDOC_PROVER_SUCCESS,
        "sig witness");

  auto W = Dense<Fp256Base>(1, c->ninputs);
  DenseFiller<Fp256Base> fs(W);
  fs.push_back(p256_base.one());
  fs.push_back(sw->e2_);
  size_t mac_idx = fs.size();
  for (size_t i = 0; i < 7; ++i)
    fill_gf2k<f_128, Fp256Base>(Fs.zero(), fs, p256_base);
  for (size_t i = 0; i < kNumIssuers; ++i)
    fs.push_back(p256_base.of_string(kIssuerPKX[i]));
  for (size_t i = 0; i < kNumIssuers; ++i)
    fs.push_back(p256_base.of_string(kIssuerPKY[i]));

  // Self-MAC the circuit's own values (no partner to bind to).
  Elt common[3] = {sw->e_, sw->dpkx_, sw->dpky_};
  gf2k ap[6];
  MACReference<f_128> mac_ref;
  SecureRandomEngine rng;
  mac_ref.sample(ap, 6, &rng);
  uint8_t buf[Fp256Base::kBytes];
  for (size_t i = 0; i < 3; ++i) {
    p256_base.to_bytes_field(buf, common[i]);
    sw->macs_[i].compute_witness(&ap[2 * i], buf);
  }
  fs.push_back(pkX);
  fs.push_back(pkY);
  sw->fill_witness(fs);

  Transcript tp(t.transcript, t.transcript_size, kTranscriptVersion);
  const f2_p256 p256_2(p256_base);
  const Elt2 omega = p256_2.of_string(kRootX, kRootY);
  const FftExtConvolutionFactory fft_b(p256_base, p256_2, omega, 1ull << 31);
  const RSFactory_b rsf_b(fft_b, p256_base);

  ZkProof<Fp256Base> zk(*c, kRate, kNreq);
  gf2k av, macs[6];
  bool ok;
  {
    ZkProver<Fp256Base, RSFactory_b> p(*c, p256_base, rsf_b);
    p.commit(zk, W, tp, rng);
    av = generate_mac_key(tp);
    compute_macs(3, common, macs, ap, av);
    size_t si = mac_idx;
    for (size_t mi = 0; mi < 6; ++mi)
      for (size_t j = 0; j < f_128::kBits; ++j)
        W.v_[si++] = macs[mi][j] ? p256_base.one() : p256_base.zero();
    for (size_t j = 0; j < f_128::kBits; ++j)
      W.v_[si++] = av[j] ? p256_base.one() : p256_base.zero();
    ok = p.prove(zk, W, tp);
    log_rss("sig: after prove (prover live)");
  }
  malloc_trim(0);
  log_rss("sig: after prove (prover freed)");

  Transcript tv(t.transcript, t.transcript_size, kTranscriptVersion);
  ZkVerifier<Fp256Base, RSFactory_b> v(*c, rsf_b, kRate, kNreq, p256_base);
  v.recv_commitment(zk, tv);
  gf2k av_v = generate_mac_key(tv);
  auto pub = Dense<Fp256Base>(1, c->npub_in);
  DenseFiller<Fp256Base> pfs(pub);
  pfs.push_back(p256_base.one());
  pfs.push_back(sw->e2_);
  for (size_t i = 0; i < 6; ++i)
    fill_gf2k<f_128, Fp256Base>(macs[i], pfs, p256_base);
  fill_gf2k<f_128, Fp256Base>(av_v, pfs, p256_base);
  for (size_t i = 0; i < kNumIssuers; ++i)
    pfs.push_back(p256_base.of_string(kIssuerPKX[i]));
  for (size_t i = 0; i < kNumIssuers; ++i)
    pfs.push_back(p256_base.of_string(kIssuerPKY[i]));
  bool vok = v.verify(zk, pub, tv);
  log_rss("sig: after verify");
  log(INFO, "sig: prove=%d verify=%d proof=%zu bytes", ok, vok, zk.size());
}

// Same, for the hash/expiry circuit ALONE (GF2_128).
void profile_hash() {
  using MdocHW = MdocHashWitness<P256, f_128>;
  const f_128 Fs;
  set_log_level(INFO);
  log(INFO, "===== independent HASH/expiry circuit (GF2_128) =====");

  std::vector<RequestedAttribute> attrs = {test::age_over_18};
  auto c = build_hash_circuit(Fs, attrs.size());
  malloc_trim(0);
  log_rss("hash: circuit resident");

  const MdocTests& t = mdoc_tests[2];
  auto hw = std::make_unique<MdocHW>(attrs.size(), p256, Fs);
  check(hw->compute_witness(t.mdoc, t.mdoc_size, t.transcript,
                            t.transcript_size, attrs.data(), attrs.size(),
                            kMdocVersion) == MDOC_PROVER_SUCCESS,
        "hash witness");

  auto W = Dense<f_128>(1, c->ninputs);
  DenseFiller<f_128> fh(W);
  fh.push_back(Fs.one());
  for (auto& a : attrs) fill_attribute(fh, a, Fs, kMdocVersion);
  fill_bit_string(fh, t.now, 20, 20, Fs);
  size_t mac_idx = fh.size();
  for (size_t i = 0; i < 7; ++i) fh.push_back(Fs.zero());

  Elt common[3] = {hw->e_, hw->dpkx_, hw->dpky_};
  gf2k ap[6];
  MacGF2Witness macw[3];
  MACReference<f_128> mac_ref;
  SecureRandomEngine rng;
  mac_ref.sample(ap, 6, &rng);
  uint8_t buf[Fp256Base::kBytes];
  for (size_t i = 0; i < 3; ++i) {
    p256_base.to_bytes_field(buf, common[i]);
    macw[i].compute_witness(&ap[2 * i]);
    fill_bit_string(fh, buf, 32, 32, Fs);
  }
  hw->fill_witness(fh, kMdocVersion);
  for (auto& m : macw) m.fill_witness(fh);

  Transcript tp(t.transcript, t.transcript_size, kTranscriptVersion);
  const RSFactory rsf_h(Fs);
  ZkProof<f_128> zk(*c, kRate, kNreq);
  gf2k av, macs[6];
  bool ok;
  {
    ZkProver<f_128, RSFactory> p(*c, Fs, rsf_h);
    p.commit(zk, W, tp, rng);
    av = generate_mac_key(tp);
    compute_macs(3, common, macs, ap, av);
    size_t hi = mac_idx;
    for (size_t mi = 0; mi < 6; ++mi) W.v_[hi++] = macs[mi];
    W.v_[hi++] = av;
    ok = p.prove(zk, W, tp);
    log_rss("hash: after prove (prover live)");
  }
  malloc_trim(0);
  log_rss("hash: after prove (prover freed)");

  Transcript tv(t.transcript, t.transcript_size, kTranscriptVersion);
  ZkVerifier<f_128, RSFactory> v(*c, rsf_h, kRate, kNreq, Fs);
  v.recv_commitment(zk, tv);
  gf2k av_v = generate_mac_key(tv);
  auto pub = Dense<f_128>(1, c->npub_in);
  DenseFiller<f_128> pfh(pub);
  pfh.push_back(Fs.one());
  for (auto& a : attrs) fill_attribute(pfh, a, Fs, kMdocVersion);
  fill_bit_string(pfh, t.now, 20, 20, Fs);
  for (size_t i = 0; i < 6; ++i) pfh.push_back(macs[i]);
  pfh.push_back(av_v);
  bool vok = v.verify(zk, pub, tv);
  log_rss("hash: after verify");
  log(INFO, "hash: prove=%d verify=%d proof=%zu bytes", ok, vok, zk.size());
}

// Memory profile: merged pipeline + each circuit measured alone. Prover state
// is released before each verify, so verifier RSS is not masked by the prover.
TEST(merged_credential, memory_profile) {
  EXPECT_TRUE(run_merged(/*sig_idx=*/2, /*hash_idx=*/2));
  profile_sig();
  profile_hash();
}

// Honest presentation: one credential, hidden issuer in the set, unexpired.
// Both proofs verify and they are bound by the shared MAC.
TEST(merged_credential, honest_presentation_verifies) {
  EXPECT_TRUE(run_merged(/*sig_idx=*/2, /*hash_idx=*/2));
}

// Attacker stitches a signature from credential #2 onto the hash of credential
// #0. The shared mac tags cannot match both e values, so verification fails.
TEST(merged_credential, mismatched_credentials_rejected) {
  EXPECT_FALSE(run_merged(/*sig_idx=*/2, /*hash_idx=*/0));
}

}  // namespace
}  // namespace proofs
