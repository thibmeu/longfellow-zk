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

// Evaluation of ISSUER HIDING in isolation -- just the signature circuit, no
// hash/expiry circuit. Compares a revealed-issuer baseline (assert_signatures,
// the issuer key is a public input) against the hidden-issuer circuit
// (assert_signatures_with_issuer_list, the key is private and proven to be one
// of a public set of N) across several set sizes N.
//
// Goal: how much does hiding cost on top of plain ECDSA verification, and how
// does it scale with the size of the accepted set?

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
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/logic.h"
#include "circuits/mac/mac_reference.h"
#include "circuits/mdoc/mdoc_examples.h"
#include "circuits/mdoc/mdoc_signature.h"
#include "circuits/mdoc/mdoc_witness.h"
#include "circuits/mdoc/mdoc_zk.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "util/log.h"
#include "util/panic.h"
#include "zk/zk_proof.h"
#include "zk/zk_prover.h"
#include "zk/zk_verifier.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

using Elt = Fp256Base::Elt;
using f_128 = GF2_128<>;
using gf2k = f_128::Elt;
using f2_p256 = Fp2<Fp256Base>;
using Elt2 = f2_p256::Elt;
using FftExtConvolutionFactory = FFTExtConvolutionFactory<Fp256Base, f2_p256>;
using RSFactory_b = ReedSolomonFactory<Fp256Base, FftExtConvolutionFactory>;

static const char kRootX[] =
    "11264922414641028187350045760969025837301884043048940872922371417158266468"
    "0802";
static const char kRootY[] =
    "84087994358540907695740461427818660560182168997182378749313018254450460212"
    "908";

constexpr size_t kRate = kLigeroRatev7;
constexpr size_t kNreq = kLigeroNreqv7;
constexpr size_t kVer = 7;      // transcript / zk-spec version
constexpr size_t kSigner = 2;   // mdoc_tests[2], signed by kIssuerPKX[1].

gf2k generate_mac_key(Transcript& t) {
  f_128 gf;
  uint8_t b[f_128::kBytes];
  t.bytes(b, f_128::kBytes);
  return gf.of_bytes_field(b).value();
}

double ms_since(std::chrono::steady_clock::time_point t) {
  return std::chrono::duration<double, std::milli>(
             std::chrono::steady_clock::now() - t)
      .count();
}
long rss_mb(const char* field) {
  FILE* f = fopen("/proc/self/status", "r");
  if (!f) return -1;
  char line[256];
  long kb = -1;
  size_t n = strlen(field);
  while (fgets(line, sizeof(line), f))
    if (strncmp(line, field, n) == 0) {
      sscanf(line + n, "%ld", &kb);
      break;
    }
  fclose(f);
  return kb / 1024;
}

// Builds the signature circuit. num_issuers == 0 -> revealed-issuer baseline
// (key is public); num_issuers >= 1 -> hidden issuer among a public set of N.
std::unique_ptr<Circuit<Fp256Base>> build(size_t num_issuers, size_t* wires,
                                          size_t* terms) {
  using CompilerBackend = CompilerBackend<Fp256Base>;
  using LogicCircuit = Logic<Fp256Base, CompilerBackend>;
  using EltW = LogicCircuit::EltW;
  using v128 = LogicCircuit::v128;
  using MdocSig = MdocSignature<LogicCircuit, Fp256Base, P256>;
  QuadCircuit<Fp256Base> Q(p256_base);
  const CompilerBackend cbk(&Q);
  const LogicCircuit lc(&cbk, p256_base);
  MdocSig mdoc_s(lc, p256, n256_order);

  if (num_issuers == 0) {
    EltW pkX = lc.eltw_input(), pkY = lc.eltw_input(), htr = lc.eltw_input();
    v128 mac[7];
    for (size_t i = 0; i < 7; ++i) mac[i] = lc.vinput<128>();
    Q.private_input();
    auto w = std::make_unique<MdocSig::Witness>();
    w->input(lc);
    mdoc_s.assert_signatures(pkX, pkY, htr, &mac[0], &mac[2], &mac[4], mac[6],
                             *w);
  } else {
    EltW htr = lc.eltw_input();
    v128 mac[7];
    for (size_t i = 0; i < 7; ++i) mac[i] = lc.vinput<128>();
    std::vector<EltW> xlist(num_issuers), ylist(num_issuers);
    for (size_t i = 0; i < num_issuers; ++i) xlist[i] = lc.eltw_input();
    for (size_t i = 0; i < num_issuers; ++i) ylist[i] = lc.eltw_input();
    Q.private_input();
    EltW pkX = lc.eltw_input(), pkY = lc.eltw_input();
    auto w = std::make_unique<MdocSig::Witness>();
    w->input(lc);
    mdoc_s.assert_signatures_with_issuer_list(htr, &mac[0], &mac[2], &mac[4],
                                              mac[6], xlist.data(),
                                              ylist.data(), num_issuers, pkX,
                                              pkY, *w);
  }
  auto circ = Q.mkcircuit(/*nc=*/1);
  *wires = Q.nwires_;     // populated during mkcircuit
  *terms = Q.nquad_terms_;
  return circ;
}

// Proves and verifies the signature circuit for the given configuration,
// reporting time / proof size / circuit size / prover & verifier RSS.
void measure(size_t num_issuers) {
  using MdocSW = MdocSignatureWitness<P256, Fp256Scalar>;
  const f_128 Fs;
  set_log_level(ERROR);  // keep the per-op chatter out of the eval line
  const char* label = num_issuers == 0 ? "revealed" : "hidden";

  size_t wires = 0, terms = 0;
  auto t = std::chrono::steady_clock::now();
  auto c = build(num_issuers, &wires, &terms);
  double compile_ms = ms_since(t);
  malloc_trim(0);
  long circuit_rss = rss_mb("VmRSS:");

  const MdocTests& mt = mdoc_tests[kSigner];
  Elt pkX = p256_base.of_string(mt.pkx), pkY = p256_base.of_string(mt.pky);
  auto sw = std::make_unique<MdocSW>(p256, p256_scalar, Fs);
  t = std::chrono::steady_clock::now();
  check(sw->compute_witness(pkX, pkY, mt.mdoc, mt.mdoc_size, mt.transcript,
                            mt.transcript_size) == MDOC_PROVER_SUCCESS,
        "sig witness");
  double witness_ms = ms_since(t);

  // Accepted set: signer at index 0, padded from the vetted key list.
  size_t avail = sizeof(kIssuerPKX) / sizeof(kIssuerPKX[0]);
  std::vector<Elt> issuerX(num_issuers), issuerY(num_issuers);
  for (size_t i = 0; i < num_issuers; ++i) {
    if (i == 0) {
      issuerX[i] = pkX;
      issuerY[i] = pkY;
    } else {
      issuerX[i] = p256_base.of_string(kIssuerPKX[i % avail]);
      issuerY[i] = p256_base.of_string(kIssuerPKY[i % avail]);
    }
  }

  auto W = Dense<Fp256Base>(1, c->ninputs);
  DenseFiller<Fp256Base> fs(W);
  fs.push_back(p256_base.one());
  if (num_issuers == 0) {
    fs.push_back(pkX);
    fs.push_back(pkY);
  }
  fs.push_back(sw->e2_);  // htr
  size_t mac_idx = fs.size();
  for (size_t i = 0; i < 7; ++i)
    fill_gf2k<f_128, Fp256Base>(Fs.zero(), fs, p256_base);
  if (num_issuers > 0) {
    for (size_t i = 0; i < num_issuers; ++i) fs.push_back(issuerX[i]);
    for (size_t i = 0; i < num_issuers; ++i) fs.push_back(issuerY[i]);
  }

  // Self-MAC the circuit's own (e, dpkx, dpky).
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
  if (num_issuers > 0) {
    fs.push_back(pkX);
    fs.push_back(pkY);
  }
  sw->fill_witness(fs);

  Transcript tp(mt.transcript, mt.transcript_size, kVer);
  const f2_p256 p256_2(p256_base);
  const Elt2 omega = p256_2.of_string(kRootX, kRootY);
  const FftExtConvolutionFactory fft_b(p256_base, p256_2, omega, 1ull << 31);
  const RSFactory_b rsf_b(fft_b, p256_base);

  ZkProof<Fp256Base> zk(*c, kRate, kNreq);
  gf2k av, macs[6];
  long prover_rss = 0;
  double prove_ms = 0;
  {
    ZkProver<Fp256Base, RSFactory_b> p(*c, p256_base, rsf_b);
    t = std::chrono::steady_clock::now();
    p.commit(zk, W, tp, rng);
    av = generate_mac_key(tp);
    for (size_t i = 0; i < 3; ++i) {
      p256_base.to_bytes_field(buf, common[i]);
      mac_ref.compute(&macs[2 * i], av, &ap[2 * i], buf);
    }
    size_t si = mac_idx;
    for (size_t mi = 0; mi < 6; ++mi)
      for (size_t j = 0; j < f_128::kBits; ++j)
        W.v_[si++] = macs[mi][j] ? p256_base.one() : p256_base.zero();
    for (size_t j = 0; j < f_128::kBits; ++j)
      W.v_[si++] = av[j] ? p256_base.one() : p256_base.zero();
    check(p.prove(zk, W, tp), "prove");
    prove_ms = ms_since(t);
    prover_rss = rss_mb("VmRSS:");
  }
  malloc_trim(0);

  Transcript tv(mt.transcript, mt.transcript_size, kVer);
  ZkVerifier<Fp256Base, RSFactory_b> v(*c, rsf_b, kRate, kNreq, p256_base);
  v.recv_commitment(zk, tv);
  gf2k av_v = generate_mac_key(tv);
  auto pub = Dense<Fp256Base>(1, c->npub_in);
  DenseFiller<Fp256Base> pfs(pub);
  pfs.push_back(p256_base.one());
  if (num_issuers == 0) {
    pfs.push_back(pkX);
    pfs.push_back(pkY);
  }
  pfs.push_back(sw->e2_);
  for (size_t i = 0; i < 6; ++i) fill_gf2k<f_128, Fp256Base>(macs[i], pfs,
                                                             p256_base);
  fill_gf2k<f_128, Fp256Base>(av_v, pfs, p256_base);
  if (num_issuers > 0) {
    for (size_t i = 0; i < num_issuers; ++i) pfs.push_back(issuerX[i]);
    for (size_t i = 0; i < num_issuers; ++i) pfs.push_back(issuerY[i]);
  }
  t = std::chrono::steady_clock::now();
  check(v.verify(zk, pub, tv), "verify");
  double verify_ms = ms_since(t);
  long verifier_rss = rss_mb("VmRSS:");

  set_log_level(INFO);
  log(INFO,
      "[EVAL] %-8s N=%-2zu | wires=%zu terms=%zu pub=%zu | compile=%.0f "
      "wit=%.1f prove=%.0f verify=%.0f ms | proof=%zu B | circ_rss=%ld "
      "prove_rss=%ld verify_rss=%ld MB",
      label, num_issuers, wires, terms, c->npub_in, compile_ms, witness_ms,
      prove_ms, verify_ms, zk.size(), circuit_rss, prover_rss, verifier_rss);
}

TEST(issuer_hiding_eval, sweep) {
  measure(0);   // revealed-issuer baseline
  measure(1);   // hidden, set of 1
  measure(2);
  measure(3);
  measure(10);
  measure(50);  // production set size
}

}  // namespace
}  // namespace proofs
