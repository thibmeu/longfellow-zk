# Hidden-issuer (anchor-hiding) credential proofs

A proof-of-concept on top of the Longfellow ZK library. It proves in zero
knowledge that an ECDSA-signed mdoc (ISO 18013-5) is:

1. signed by an issuer from an accepted set, without revealing which one, and
2. not expired (`validFrom <= now <= validUntil`), opening only chosen attributes.

Part (1) is the point: prove the signing key is one of N public keys while
keeping the key itself secret.

## Relation to MoLE

In [MoLE](https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-schlesinger-mole-architecture.html)
(Moderation of unLinkable Endorsements), part (1) is **anchor hiding**:

> *Anchor-hiding:* presentations reveal only that an Anchor exists within the
> Moderator's trusted set, but not which Anchor issued the Anchor credential.

| MoLE | here |
|------|------|
| Anchor | the ECDSA issuer that signs the mdoc |
| Moderator's trusted set | the public issuer list (N keys) |
| Client | prover |
| Site / Moderator | verifier |
| anchor-hiding | the issuer-list signature circuit |

So "hidden issuer among N" is anchor-hiding: prove the signer is one of the
trusted Anchors, not which one.

## Construction

Built on the Longfellow scheme,
[draft-google-cfrg-libzk-01](https://datatracker.ietf.org/doc/html/draft-google-cfrg-libzk-01)
(Ligero commitments + sumcheck; see §6.3 for the circuit format and §6.6 for
constraint generation). The draft specifies the ZK system only; the mdoc/ECDSA
statement comes from *Anonymous credentials from ECDSA*
([eprint 2024/2010](https://eprint.iacr.org/2024/2010)).

A presentation is two circuits over two fields, bound by a MAC, which is the
split `mdoc_zk.cc` already uses:

```
signature circuit (F_p256)            hash circuit (GF(2^128))
  ECDSA verify (issuer + device key)    SHA-256(MSO) + CBOR parse
  issuer in {N} via product-of-diffs    validFrom <= now <= validUntil
  MAC(e, dpkx, dpky)                    MAC(e, dpkx, dpky)
              \------ same a_v, same mac tags ------/
```

Both circuits MAC the shared `(e, dpkx, dpky)` under a verifier-chosen `a_v`.
Identical tags in both proofs bind them to one credential.

Anchor-hiding lives in the signature circuit:
`MdocSignature::assert_signatures_with_issuer_list` proves
`prod_i (pkX - issuer_pkX[i]) = 0` (same for `pkY`). The issuer keys are public
inputs given at prove/verify time; only the set size N is baked into the
circuit, so the accepted set can change without recompiling.

## Tests

| File | Covers |
|------|--------|
| `issuer_hiding_eval_test.cc` | Anchor-hiding alone. Revealed baseline vs hidden at N = 1,2,3,10,50. |
| `merged_credential_test.cc` | Full presentation, MAC-bound. Honest case verifies; a signature stitched onto another credential's hash is rejected. Has a `memory_profile`. |
| `issuer_set_poc_test.cc` | Component PoCs: hidden-issuer and expiry, each in isolation. |

## Reproducing

Dependencies (Debian/Ubuntu):

```sh
sudo apt install -y build-essential clang cmake libssl-dev libzstd-dev \
                    libgtest-dev libbenchmark-dev zlib1g-dev
```

Build and run from the repo root:

```sh
CXX=clang++ cmake -D CMAKE_BUILD_TYPE=Release -S lib -B build \
    --install-prefix "$PWD/install"
cd build

# Anchor-hiding sweep (~6 s):
make issuer_hiding_eval_test -j8 && ./circuits/mdoc/issuer_hiding_eval_test

# Full presentation + memory profile (hash circuit compiles ~15 s):
make merged_credential_test -j8
./circuits/mdoc/merged_credential_test --gtest_filter='*memory_profile*'
./circuits/mdoc/merged_credential_test   # honest + rejection
```

Grep the output for `[EVAL]`, `[BENCH-MERGE]`, and `[RSS]`.

## Results

Thinkpad T480S, Release build. Ligero v7 parameters (rate 7, 132 queries,
~109-bit statistical security). Compile is a one-time, cacheable step (shipped
circuit ~250 KB compressed); the numbers below are steady-state unless noted.

### Anchor-hiding alone (signature circuit only)

| Config | Wires | Prove | Verify | Proof | Prover RAM | Verifier RAM |
|--------|-------|-------|--------|-------|------------|--------------|
| revealed issuer | 223,876 | 182 ms | 104 ms | 434,464 B | 37 MB | 27 MB |
| hidden, N=3 | 223,896 | 191 ms | 104 ms | 434,464 B | 46 MB | 28 MB |
| hidden, N=50 | 224,204 | 184 ms | 101 ms | 434,464 B | 46 MB | 28 MB |

Hiding is close to free. Each issuer adds ~7 wires and 2 public inputs; time and
proof size do not move with N (the proof is byte-identical). The cost is the
ECDSA verification, which you pay regardless.

### Full presentation (anchor-hiding + expiry + disclosure)

| Metric | Value |
|--------|-------|
| Prove (commit+prove, both circuits) | ~0.65 s |
| Verify | ~0.29 s |
| Proof size | 877 KB (sig 434 KB + hash 443 KB + 96 B tags) |
| Prover RAM (peak, transient) | ~255 MB |
| Verifier RAM | ~138 MB |
| Compile (one-time) | sig ~0.7 s, hash ~15 s |

The hash/expiry circuit (SHA-256 over the signed MSO on GF(2^128), ~3.45 M
wires) dominates time, size, and memory. Anchor-hiding is a rounding error next
to it.

## Comparing with other constructions

This is one route to anchor-hiding: ZK proofs over legacy ECDSA/mdoc credentials
you cannot reissue. The cost is verifying SHA-256 and ECDSA in-circuit, not the
hiding.

A different route is the blind-issuance scheme in
[MoLE PR #17](https://github.com/Moderation-of-unLinkable-Endorsements/internet-drafts/pull/17)
("Anchor Crypto Outline": two-round blind issuance, hash-to-curve, Schnorr
proofs). It controls issuance, so it can be much cheaper.

## Caveats

- PoC: the anchor-hiding circuit runs in tests, not through the `mdoc_zk.h` C API
  or the Go verifier service.
- RAM is measured with the circuit compiled in-process. Production parses a
  ~250 KB circuit from bytes and adds a ~130 MB decompress buffer at load, on
  both sides.
- Single-machine PoC measurements, not audited benchmarks.
