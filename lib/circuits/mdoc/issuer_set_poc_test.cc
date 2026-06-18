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

// Proof-of-concept for a credential system that proves, in zero knowledge:
//   1. the credential is signed by an issuer drawn from a small accepted set
//      (here 3), without revealing which one  -- the "hidden issuer" property;
//   2. the credential is not expired (validFrom <= now <= validUntil).
//
// (1) exercises the issuer-list signature circuit (mdoc_signature.h), (2)
// exercises the hash circuit's validity check (mdoc_hash.h). Both run on P256
// so the matched pass/fail ZK harnesses (run2_test_zk / run_failing_test_zk2)
// apply. Fusing both circuits into one production bundle is deliberately out of
// scope for the PoC.

#include "circuits/mdoc/mdoc_signature.h"

#include <stdint.h>

#include <chrono>
#include <cstddef>
#include <memory>
#include <vector>

#include "algebra/fp_p128.h"
#include "arrays/dense.h"
#include "circuits/compiler/circuit_dump.h"
#include "circuits/compiler/compiler.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/logic.h"
#include "circuits/mac/mac_reference.h"
#include "circuits/mdoc/mdoc_examples.h"
#include "circuits/mdoc/mdoc_hash.h"
#include "circuits/mdoc/mdoc_test_attributes.h"
#include "circuits/mdoc/mdoc_witness.h"
#include "circuits/mdoc/mdoc_zk.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "random/secure_random_engine.h"
#include "sumcheck/circuit.h"
#include "util/log.h"
#include "util/panic.h"
#include "zk/zk_testing.h"
#include "gtest/gtest.h"

namespace proofs {
namespace {

using gf2k = GF2_128<>::Elt;
using Clock = std::chrono::steady_clock;

static double ms_since(Clock::time_point t) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t).count();
}

// Runs prove + verify, timing each separately and reporting proof size. Same
// flow as zk_testing.h's run2_test_zk, but instrumented for the PoC benchmark.
template <class Field>
void prove_verify_timed(const char* tag, const Circuit<Field>& circuit,
                        Dense<Field>& W, const Dense<Field>& pub,
                        const Field& base, const typename Field::Elt& root_x,
                        const typename Field::Elt& root_y, size_t root_order) {
  using Field2 = Fp2<Field>;
  using FftExtConvolutionFactory = FFTExtConvolutionFactory<Field, Field2>;
  using RSFactory = ReedSolomonFactory<Field, FftExtConvolutionFactory>;
  const Field2 base_2(base);
  const typename Field2::Elt omega{root_x, root_y};
  const FftExtConvolutionFactory fft(base, base_2, omega, root_order);
  const RSFactory rsf(fft, base);

  ZkProof<Field> zkpr(circuit, kLigeroRate, kLigeroNreq);
  Transcript tp((uint8_t*)"zk_test", 7, kVersion);
  SecureRandomEngine rng;
  ZkProver<Field, RSFactory> prover(circuit, base, rsf);

  auto t = Clock::now();
  prover.commit(zkpr, W, tp, rng);
  EXPECT_TRUE(prover.prove(zkpr, W, tp));
  double prove_ms = ms_since(t);

  std::vector<uint8_t> zbuf;
  zkpr.write(zbuf, base);

  ZkProof<Field> zkpv(circuit, kLigeroRate, kLigeroNreq);
  ReadBuffer rb(zbuf);
  EXPECT_TRUE(zkpv.read(rb, base));
  ZkVerifier<Field, RSFactory> verifier(circuit, rsf, kLigeroRate, kLigeroNreq,
                                        base);
  Transcript tv((uint8_t*)"zk_test", 7, kVersion);
  t = Clock::now();
  verifier.recv_commitment(zkpv, tv);
  EXPECT_TRUE(verifier.verify(zkpv, pub, tv));
  double verify_ms = ms_since(t);

  // Circuit size (wires/terms) is logged separately by dump_info at compile.
  log(INFO,
      "[BENCH] %s: layers=%zu inputs=%zu pub=%zu | prove %.0f ms, verify "
      "%.0f ms, proof %zu bytes",
      tag, circuit.nl, circuit.ninputs, circuit.npub_in, prove_ms, verify_ms,
      zbuf.size());
}

// Same as prove_verify_timed but over the base field directly (no Fp2
// extension), matching zk_testing.h's run_test_zk. This is the path
// production uses for the hash circuit on the small Fp128 field.
template <class Field>
void prove_verify_timed_base(const char* tag, const Circuit<Field>& circuit,
                             Dense<Field>& W, const Dense<Field>& pub,
                             const Field& F, const typename Field::Elt& omega,
                             uint64_t omega_order) {
  using FftConvolutionFactory = FFTConvolutionFactory<Field>;
  using RSFactory = ReedSolomonFactory<Field, FftConvolutionFactory>;
  const FftConvolutionFactory fft(F, omega, omega_order);
  const RSFactory rsf(fft, F);

  ZkProof<Field> zkpr(circuit, kLigeroRate, kLigeroNreq);
  Transcript tp((uint8_t*)"zk_test", 7, kVersion);
  SecureRandomEngine rng;
  ZkProver<Field, RSFactory> prover(circuit, F, rsf);

  auto t = Clock::now();
  prover.commit(zkpr, W, tp, rng);
  EXPECT_TRUE(prover.prove(zkpr, W, tp));
  double prove_ms = ms_since(t);

  std::vector<uint8_t> zbuf;
  zkpr.write(zbuf, F);

  ZkProof<Field> zkpv(circuit, kLigeroRate, kLigeroNreq);
  ReadBuffer rb(zbuf);
  EXPECT_TRUE(zkpv.read(rb, F));
  ZkVerifier<Field, RSFactory> verifier(circuit, rsf, kLigeroRate, kLigeroNreq,
                                        F);
  Transcript tv((uint8_t*)"zk_test", 7, kVersion);
  t = Clock::now();
  verifier.recv_commitment(zkpv, tv);
  EXPECT_TRUE(verifier.verify(zkpv, pub, tv));
  double verify_ms = ms_since(t);

  log(INFO,
      "[BENCH] %s: layers=%zu inputs=%zu pub=%zu | prove %.0f ms, verify "
      "%.0f ms, proof %zu bytes",
      tag, circuit.nl, circuit.ninputs, circuit.npub_in, prove_ms, verify_ms,
      zbuf.size());
}

// Accepted set is exactly 3 issuers, as requested.
constexpr size_t kNumIssuers = 3;

// P256 root of unity for the ZK harness; same values used by mdoc_signature_test.
constexpr uint64_t kRootOrder = 1ull << 31;
static const char kOmegaX[] =
    "11264922414641028187350045760969025837301884043048940872922371417158266468"
    "0802";
static const char kOmegaY[] =
    "84087994358540907695740461427818660560182168997182378749313018254450460212"
    "908";

// mdoc_tests[2] (Canonical playground) is signed by kIssuerPKX[1]/kIssuerPKY[1],
// so a set drawn from indices {0,1,2} contains the signer and {3,4,5} does not.
constexpr size_t kSignerTest = 2;

// Builds the issuer-list signature circuit for `kNumIssuers` accepted issuers,
// computes the witness for the mdoc_tests[kSignerTest] credential, and runs the
// ZK prover/verifier. `accepted_idx` selects which kIssuerPK* entries form the
// accepted set. If the signer is not among them the proof must fail.
void run_issuer_set(const size_t accepted_idx[kNumIssuers], bool expect_ok) {
  using MdocSw = MdocSignatureWitness<P256, Fp256Scalar>;
  using Elt = Fp256Base::Elt;
  set_log_level(INFO);

  std::unique_ptr<Circuit<Fp256Base>> CIRCUIT;

  // ======== compile time =========================
  auto t_compile = Clock::now();
  {
    using CompilerBackend = CompilerBackend<Fp256Base>;
    using LogicCircuit = Logic<Fp256Base, CompilerBackend>;
    using EltW = LogicCircuit::EltW;
    using v128 = LogicCircuit::v128;
    using MdocSig = MdocSignature<LogicCircuit, Fp256Base, P256>;
    QuadCircuit<Fp256Base> Q(p256_base);
    const CompilerBackend cbk(&Q);
    const LogicCircuit LC(&cbk, p256_base);

    MdocSig mdoc_sig(LC, p256, n256_order);

    // public inputs: transcript hash, MACs, and the accepted issuer key list.
    EltW htr = LC.eltw_input();
    v128 emac[2] = {LC.vinput<128>(), LC.vinput<128>()};
    v128 xmac[2] = {LC.vinput<128>(), LC.vinput<128>()};
    v128 ymac[2] = {LC.vinput<128>(), LC.vinput<128>()};
    v128 a_v = LC.vinput<128>();
    EltW xlist[kNumIssuers], ylist[kNumIssuers];
    for (size_t i = 0; i < kNumIssuers; ++i) xlist[i] = LC.eltw_input();
    for (size_t i = 0; i < kNumIssuers; ++i) ylist[i] = LC.eltw_input();

    // private inputs: the actual issuer key that signed this credential.
    Q.private_input();
    EltW pkX = LC.eltw_input(), pkY = LC.eltw_input();
    MdocSig::Witness vwc;
    vwc.input(LC);

    mdoc_sig.assert_signatures_with_issuer_list(
        htr, emac, xmac, ymac, a_v, xlist, ylist, kNumIssuers, pkX, pkY, vwc);

    CIRCUIT = Q.mkcircuit(/*nc=*/1);
    dump_info("issuer_set signature", Q);
  }
  double compile_ms = ms_since(t_compile);

  // ======== Witness ===============================
  auto t_wit = Clock::now();
  GF2_128<> gf;
  gf2k ap[6], mac[6];
  gf2k av = gf.of_scalar_field(2983471870111);
  Elt pkX, pkY;
  Elt issuerX[kNumIssuers], issuerY[kNumIssuers];
  MdocSw sw(p256, p256_scalar, gf);
  {
    const uint8_t* mdoc = mdoc_tests[kSignerTest].mdoc;
    pkX = p256_base.of_string(mdoc_tests[kSignerTest].pkx);
    pkY = p256_base.of_string(mdoc_tests[kSignerTest].pky);
    MdocProverErrorCode ok = sw.compute_witness(
        pkX, pkY, mdoc, mdoc_tests[kSignerTest].mdoc_size,
        mdoc_tests[kSignerTest].transcript,
        mdoc_tests[kSignerTest].transcript_size);
    check(ok == MDOC_PROVER_SUCCESS, "Could not compute signature witness");

    MACReference<GF2_128<>> mac_ref;
    SecureRandomEngine rng;
    mac_ref.sample(ap, 6, &rng);
    uint8_t buf[Fp256Base::kBytes];
    Elt tt[3] = {sw.e_, sw.dpkx_, sw.dpky_};
    for (size_t i = 0; i < 3; ++i) {
      p256_base.to_bytes_field(buf, tt[i]);
      sw.macs_[i].compute_witness(&ap[2 * i], buf);
      mac_ref.compute(&mac[2 * i], av, &ap[2 * i], buf);
    }

    for (size_t i = 0; i < kNumIssuers; ++i) {
      issuerX[i] = p256_base.of_string(kIssuerPKX[accepted_idx[i]]);
      issuerY[i] = p256_base.of_string(kIssuerPKY[accepted_idx[i]]);
    }
  }

  // ========= Fill witness =========================
  auto W = Dense<Fp256Base>(1, CIRCUIT->ninputs);
  auto pub = Dense<Fp256Base>(1, CIRCUIT->npub_in);
  DenseFiller<Fp256Base> filler(W);
  DenseFiller<Fp256Base> pub_filler(pub);

  filler.push_back(p256_base.one());
  pub_filler.push_back(p256_base.one());
  filler.push_back(sw.e2_);
  pub_filler.push_back(sw.e2_);
  for (size_t i = 0; i < 6; ++i) {
    fill_gf2k<GF2_128<>, Fp256Base>(mac[i], filler, p256_base);
    fill_gf2k<GF2_128<>, Fp256Base>(mac[i], pub_filler, p256_base);
  }
  fill_gf2k<GF2_128<>, Fp256Base>(av, filler, p256_base);
  fill_gf2k<GF2_128<>, Fp256Base>(av, pub_filler, p256_base);
  for (size_t i = 0; i < kNumIssuers; ++i) {
    filler.push_back(issuerX[i]);
    pub_filler.push_back(issuerX[i]);
  }
  for (size_t i = 0; i < kNumIssuers; ++i) {
    filler.push_back(issuerY[i]);
    pub_filler.push_back(issuerY[i]);
  }
  filler.push_back(pkX);
  filler.push_back(pkY);
  sw.fill_witness(filler);
  double witness_ms = ms_since(t_wit);

  // =========== ZK prover/verifier =================
  Elt ox = p256_base.of_string(kOmegaX);
  Elt oy = p256_base.of_string(kOmegaY);
  if (expect_ok) {
    log(INFO, "[BENCH] issuer_set: compile %.0f ms, witness %.0f ms",
        compile_ms, witness_ms);
    prove_verify_timed("issuer_set", *CIRCUIT, W, pub, p256_base, ox, oy,
                       kRootOrder);
  } else {
    run_failing_test_zk2(*CIRCUIT, W, pub, p256_base, ox, oy, kRootOrder);
  }
}

// Issuer is one of the 3 accepted keys -> proof verifies, issuer stays hidden.
TEST(issuer_set_poc, hidden_issuer_accepts_member) {
  const size_t accepted[kNumIssuers] = {0, 1, 2};  // includes signer (idx 1)
  run_issuer_set(accepted, /*expect_ok=*/true);
}

// Issuer is not in the accepted set -> proof fails.
TEST(issuer_set_poc, hidden_issuer_rejects_nonmember) {
  const size_t accepted[kNumIssuers] = {3, 4, 5};  // excludes signer (idx 1)
  run_issuer_set(accepted, /*expect_ok=*/false);
}

// Builds the hash circuit (which enforces validFrom <= now <= validUntil) for
// the mdoc_tests[3] credential at the given `now`, then hands the circuit and
// witness to `run_zk` (which proves/verifies, or asserts failure). Templated on
// the proof field so the same body serves both P256 and the production Fp128.
template <class Field, class RunZk>
void run_expiry(const char* tag, const Field& F, const uint8_t* now,
                RunZk run_zk) {
  using MdocHw = MdocHashWitness<P256, Field>;
  set_log_level(INFO);

  std::vector<RequestedAttribute> attrs = {test::age_over_18};
  std::unique_ptr<Circuit<Field>> CIRCUIT;

  // ======== compile time =========================
  auto t_compile = Clock::now();
  {
    using CompilerBackend = CompilerBackend<Field>;
    using LogicCircuit = Logic<Field, CompilerBackend>;
    using v8 = typename LogicCircuit::v8;
    using v256 = typename LogicCircuit::v256;
    using MdocHash = MdocHash<LogicCircuit, Field>;
    QuadCircuit<Field> Q(F);
    const CompilerBackend cbk(&Q);
    const LogicCircuit LC(&cbk, F);

    std::vector<typename MdocHash::OpenedAttribute> oa(attrs.size());
    MdocHash mdoc_hash(LC);
    for (size_t ai = 0; ai < attrs.size(); ++ai) oa[ai].input(LC);

    v8 nowc[20];
    for (size_t i = 0; i < 20; ++i) nowc[i] = LC.template vinput<8>();

    Q.private_input();
    v256 e = LC.template vinput<256>();
    v256 dpkx = LC.template vinput<256>();
    v256 dpky = LC.template vinput<256>();
    typename MdocHash::Witness vwc(attrs.size());
    vwc.input(LC);

    mdoc_hash.assert_valid_hash_mdoc(oa.data(), nowc, e, dpkx, dpky, vwc);

    CIRCUIT = Q.mkcircuit(/*nc=*/1);
    dump_info("issuer_set hash+expiry", Q);
  }
  double compile_ms = ms_since(t_compile);

  // ======== Witness ===============================
  auto t_wit = Clock::now();
  constexpr size_t t_ind = 3;
  MdocHw hw(attrs.size(), p256, F);
  MdocProverErrorCode ok = hw.compute_witness(
      mdoc_tests[t_ind].mdoc, mdoc_tests[t_ind].mdoc_size,
      mdoc_tests[t_ind].transcript, mdoc_tests[t_ind].transcript_size,
      attrs.data(), attrs.size(), 7 /* version */);
  check(ok == MDOC_PROVER_SUCCESS, "Could not compute hash witness");

  // ========= Fill witness =========================
  auto W = Dense<Field>(1, CIRCUIT->ninputs);
  auto pub = Dense<Field>(1, CIRCUIT->npub_in);
  DenseFiller<Field> filler(W);
  DenseFiller<Field> pub_filler(pub);
  filler.push_back(F.one());
  pub_filler.push_back(F.one());
  for (size_t ai = 0; ai < attrs.size(); ++ai) {
    fill_attribute(filler, attrs[ai], F, 7 /* version */);
    fill_attribute(pub_filler, attrs[ai], F, 7 /* version */);
  }
  fill_bit_string(filler, now, 20, 20, F);
  fill_bit_string(pub_filler, now, 20, 20, F);

  uint8_t buf[Fp256Base::kBytes];
  Fp256Base::Elt tt[3] = {hw.e_, hw.dpkx_, hw.dpky_};
  for (size_t i = 0; i < 3; ++i) {
    p256_base.to_bytes_field(buf, tt[i]);
    fill_bit_string(filler, buf, 32, 32, F);
  }
  hw.fill_witness(filler, 7);
  double witness_ms = ms_since(t_wit);

  // =========== ZK prover/verifier =================
  log(INFO, "[BENCH] %s: compile %.0f ms, witness %.0f ms", tag, compile_ms,
      witness_ms);
  run_zk(*CIRCUIT, W, pub);
}

// `now` inside the validity window -> proof verifies. P256 reference run.
TEST(issuer_set_poc, accepts_unexpired) {
  run_expiry(
      "expiry-p256", p256_base, mdoc_tests[3].now,
      [](const Circuit<Fp256Base>& c, Dense<Fp256Base>& W,
         const Dense<Fp256Base>& pub) {
        prove_verify_timed("expiry-p256", c, W, pub, p256_base,
                           p256_base.of_string(kOmegaX),
                           p256_base.of_string(kOmegaY), kRootOrder);
      });
}

// `now` past validUntil -> proof fails (credential expired).
TEST(issuer_set_poc, rejects_expired) {
  run_expiry(
      "expiry-p256-reject", p256_base, (const uint8_t*)"2099-01-01T00:00:00Z",
      [](const Circuit<Fp256Base>& c, Dense<Fp256Base>& W,
         const Dense<Fp256Base>& pub) {
        run_failing_test_zk2(c, W, pub, p256_base,
                             p256_base.of_string(kOmegaX),
                             p256_base.of_string(kOmegaY), kRootOrder);
      });
}

// Realistic production numbers: same expiry circuit on the small Fp128 field.
TEST(issuer_set_poc, accepts_unexpired_fp128) {
  const Fp128<> Fg;
  run_expiry("expiry-fp128", Fg, mdoc_tests[3].now,
             [&Fg](const Circuit<Fp128<>>& c, Dense<Fp128<>>& W,
                   const Dense<Fp128<>>& pub) {
               prove_verify_timed_base(
                   "expiry-fp128", c, W, pub, Fg,
                   Fg.of_string("164956748514267535023998284330560247862"),
                   1ull << 32);
             });
}

}  // namespace
}  // namespace proofs
