module
public import TuranAnalysis
public import TransitionFinalize
@[expose] public section
namespace ThetaConcavity.Transition
open Real ThetaConcavity.Ray ThetaLevelNine.Analysis
noncomputable section

def localMajor (L : Coeff → ℝ) (C : List Coeff) : ℝ := (C.map L).sum

def localWeight (R Q m : ℝ) (a : Coeff) : ℝ :=
  |(a.1:ℝ)| *R^a.2.1*Q^a.2.2*m^(2*a.2.2)

theorem local_poly_bound (L : List Coeff) {r q m R Q : ℝ}
    (hr : 0≤r) (hr1 : r≤R) (hq : 0≤q) (hq1 : q≤Q) (hm : 0≤m) :
    |ThetaConcavity.Ray.polyEval L r (m^2*q)|≤localMajor (localWeight R Q m) L := by
  have hR : 0≤R := hr.trans hr1
  have hQ : 0≤Q := hq.trans hq1
  induction L with
  | nil => simp [ThetaConcavity.Ray.polyEval,localMajor]
  | cons a as ih =>
    have ha : |ThetaConcavity.Ray.coeffEval r (m^2*q) a|≤localWeight R Q m a := by
      unfold ThetaConcavity.Ray.coeffEval localWeight
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr _),
          abs_of_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hq) _)]
      calc
        _ ≤ |(a.1:ℝ)| *R^a.2.1*(m^2*Q)^a.2.2 := by gcongr
        _ = _ := by rw [mul_pow,← pow_mul];ring
    change |ThetaConcavity.Ray.coeffEval r (m^2*q) a+ThetaConcavity.Ray.polyEval as r (m^2*q)|≤_
    exact (abs_add_le ..).trans (add_le_add ha ih)

theorem first_mode_error {j : ℕ} {r U V E : ℝ} (hε : epsilon r≤E)
    (hp : |p j r (4*q 1 r)|≤U) (hρ : |rho j r|≤V) :
    |A j r-p j r (q 1 r)|≤E*U+V := by
  have he0 : 0≤epsilon r := by unfold epsilon;positivity
  rw [two_mode_decomposition]
  have he : p j r (q 1 r)+epsilon r*p j r (4*q 1 r)+rho j r-p j r (q 1 r)=epsilon r*p j r (4*q 1 r)+rho j r := by ring
  rw [he]
  calc
    _ ≤ |epsilon r*p j r (4*q 1 r)|+|rho j r| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg he0]
      exact add_le_add (mul_le_mul hε hp (abs_nonneg _) (he0.trans hε)) hρ

end
end ThetaConcavity.Transition
