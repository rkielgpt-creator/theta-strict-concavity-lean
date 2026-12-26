# Verification

## Earlier eight-target package

The eight compared statements formalize Theorem 1.1 and Corollaries 1.3 and 8.1 of the published paper, including every analytic and integrability hypothesis used in those statements.

Toolchain: Lean 4.36.0-rc2. Mathlib: 69552756cd8a2d2d48763cf7279fd814d6a1224d.

The complete proof and an independently written Challenge compiled successfully. All eight Solution declarations passed an axiom audit: only `propext`, `Classical.choice`, and `Quot.sound`. The eight intentional proof holes in the Challenge are excluded from the Solution. The whole-source audit reached 1,777 safe declarations.

The exact separately elaborated Challenge and Solution exports previously passed the statement and axiom comparison stage; the local sandbox could not launch the three kernel subprocesses because it could not create the loopback NETLINK_ROUTE socket. Each unchanged stock kernel was then run directly on the identical Solution export and returned exit code zero. Con-ron accepted 56,043 declarations in verified mode.

- Challenge export SHA-256: `05aec1911eed30b4f44b9c78cdfe0fa727917ed44e19a0b9892b59265ecb00e4`.
- Solution export SHA-256: `c1cb4829989ff9ddd2d5717e106690849323ae17096e138df633c2d419377aad`.

The complete command is `bash reproduce-exports.sh` after obtaining the pinned dependencies. These local mechanical checks do not constitute official Palomar verification or editorial acceptance. No special exception to registry verification is requested.

## Endpoint revision

The new comparator contains ten statements: positivity of S on the nonnegative domain, the original positive-domain statements, and two explicit analytic-extension inequalities including t=0. The original proof dependencies are unchanged. The added endpoint proof wrappers use the existing actual analytic extension and theorems in GlobalProof and TuranGlobal. The original eight-target submission passed official mechanical verification. The new package requires its own exact full preflight and ordinary review. No claim of editorial acceptance is made.

### Revised ten-target local verification

The revised Registration and standalone Challenge were separately elaborated on
Lean 4.36.0-rc2 using the unchanged, previously rebuilt 56 proof modules.
The revised Solution compiled without warnings. The Challenge emitted exactly
its ten intentional proof-hole warnings. All ten named statements have a
separate standard-axiom audit, reaching only propext, Classical.choice and
Quot.sound. A local Lean definitional-type comparison independently checked
each of the ten Challenge signatures against the actual Solution declaration,
after changing only the Challenge namespace to avoid name collisions. All ten
comparisons passed.

The exact local check sources, logs and checked source hashes are in
audit/FinalTen*. These are local Lean checks, not the official Palomar
comparator, external-kernel pipeline, or editorial determination. The ordinary
full Palomar workflow remains required for this revised package.
