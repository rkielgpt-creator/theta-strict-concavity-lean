# Strict concavity for a Jacobi-theta Turán determinant

A Lean 4 formalization of Ryan Kielhorn's published [Strict Concavity for a Jacobi-Theta Turán Determinant: A Solution of Csordas's Open Problem 4.14](https://doi.org/10.5281/zenodo.21894122).

The main theorem, `ThetaConcavityRegistration.strict_log_turan_concavity`, states that the second derivative of the logarithm of the specified Turán function is strictly negative for every positive real parameter. The ten compared statements in `ThetaConcavityChallenge.lean` and `ThetaConcavityRegistration.lean` also express strict positivity of the kernel and Turán function and strict negativity of the third derivative Hankel determinant, existence of the actual moments and their double Turán inequality, and the rank-five derivative determinant counterexample at zero and in a right neighborhood. The mathematical definitions are independently stated in each module.

## Exact compared statements

For the real theta series Φ in equation (1), the square-root parametrization S(t)=Φ(√t), and F(t)=(S′(t))²−S(t)S″(t), the comparison establishes:

- `kernel_positive`, `turan_positive`: S(t)>0 for every real t≥0, and F(t)>0 for every real t>0.
- `determinant_negative`: det(S⁽ⁱ⁺ʲ⁾(t)) for 0≤i,j≤2 is strictly negative for every real t>0.
- `determinant_negative_extended`, `turan_positive_extended`: for the actual analytic extension of S, the rank-three determinant is strictly negative and the Turán function is strictly positive for each real t≥0, including equation (5) at zero.
- `strict_log_turan_concavity`: (log F)″(t)<0 for every real t>0.
- `moment_integrable`: u↦u²ᵏΦ(u) is integrable on (0,∞) for every natural k.
- `double_turan`: with b(k)=∫₀^∞ u²ᵏΦ(u) du, γ(k)=k!b(k)/(2k)!, and T(k)=γ(k)²−γ(k−1)γ(k+1), the inequality T(k)²−T(k−1)T(k+1)≥0 holds for every natural k≥2.
- `rank_five_interval`: the 5×5 derivative Hankel determinant D5 of the analytic continuation of S at zero satisfies −332228·10¹⁸≤D5(0)≤−332227·10¹⁸.
- `rank_five_local_negative`: there exists a positive real η such that D5(t)<0 for every real 0≤t<η.

The continuation uses S for nonnegative t and the even Taylor coefficients of Φ for negative t; the Solution proves agreement with the analytic extension.

The analytic proof is divided into a compact interval, eight transition slices, and the unbounded ray. The compact branch uses exact rational coefficient, Bernstein and analytic tail bounds, including the extension at zero. The transition and ray proofs account for the full infinite theta series. Positivity of the Turán function is proved directly, so the principal theorem does not require an additional positivity premise.

## Reproduction

Use the pinned Lean toolchain and Mathlib revision. Run:

```sh
lake exe cache get
lake build ThetaConcavityRegistration ThetaConcavityChallenge
bash reproduce-exports.sh
```

The canonical Challenge deliberately contains ten proof holes solely for statement comparison. The Solution and its dependencies do not use those holes. The original eight-target comparison passed local and official mechanical checks. The revised ten-target Solution, standalone Challenge, standard-axiom audit and local Lean definitional-type comparison all pass. The ordinary full Palomar preflight for this revision is separate. See `VERIFICATION.md` for the precise verification status.

## Scope, provenance and license

The formalization addresses Theorem 1.1 and Corollaries 1.3 and 8.1 of the published paper. The moment consequence follows directly from the proved ordered kernel determinant, exact integration by parts and Andréief integral identity. The separate companion ninth-derivative paper is not included. Neither the theorem nor this formalization resolves the Riemann hypothesis. See `SOURCE-PROVENANCE.md` for the exact original records and `formalization.yaml` for references and AI-assistance disclosure.

Licensed under CC BY 4.0.
