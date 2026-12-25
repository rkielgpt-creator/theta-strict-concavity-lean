module
public import MomentCurve
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
namespace ThetaConcavity
open Polynomial Real Filter Set MeasureTheory
open ThetaLevelNine.Analysis
open scoped Topology
noncomputable section

def decayMass (P : ℝ[X]) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j| * ((2:ℝ)^j * (j.factorial:ℝ))

theorem decayMass_nonneg (P : ℝ[X]) : 0 ≤ decayMass P :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem poly_exp_half_bound (P : ℝ[X]) {q : ℝ} (hq : 0≤q) :
    |P.eval q| *exp (-(q/2)) ≤ decayMass P := by
  rw [P.eval_eq_sum_range]
  calc
    _ ≤ (∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i*q^i|)*exp (-(q/2)) :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (exp_nonneg _)
    _ = ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i| * (q^i*exp (-(q/2))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul,abs_of_nonneg (pow_nonneg hq _)]
      ring
    _ ≤ decayMass P := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h := Real.pow_div_factorial_le_exp (q/2) (show 0≤q/2 by positivity) i
      have hn : (0:ℝ) < (i.factorial:ℝ) := by positivity
      have h1 := (div_le_iff₀ hn).mp h
      have h2 := mul_le_mul_of_nonneg_right h1 (exp_nonneg (-(q/2)))
      have he : exp (q/2)*exp (-(q/2))=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
      rw [mul_comm (exp (q/2)) (i.factorial:ℝ),mul_assoc,he,mul_one] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0:ℝ)≤2) i)
      convert h3 using 1
      rw [←mul_assoc,←mul_pow]
      congr 1
      ring

theorem mode_decay (P : ℝ[X]) (n : ℕ) {u : ℝ} (hu : 0≤u) :
    |mode 1 P (n+1) u| ≤ decayMass P * (exp (-u) * exp (-((n+1:ℕ):ℝ))) := by
  let m : ℝ := ((n+1:ℕ):ℝ)
  have hm : 1≤m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hp : 2≤Real.pi := by linarith [Real.pi_gt_three]
  have he : 1+4*u ≤ exp (4*u) := by linarith [Real.add_one_le_exp (4*u)]
  have hq : 4*u+2*m ≤ q (n+1) u := by
    calc
      4*u+2*m ≤ 2*m^2*(1+4*u) := by
        nlinarith [mul_nonneg (show 0≤m^2-m by nlinarith) (show 0≤1+4*u by linarith),
          mul_nonneg hu (show 0≤m^2-1 by nlinarith)]
      _ ≤ Real.pi*m^2*exp (4*u) := by
        gcongr
      _ = q (n+1) u := rfl
  have hq0 : 0≤q (n+1) u := by unfold q; positivity
  have hfactor : exp (u-q (n+1) u/2) ≤ exp (-u)*exp (-m) := by
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)
  rw [mode,one_mul,abs_mul,abs_of_nonneg (exp_nonneg _)]
  calc
    _ = (|P.eval (q (n+1) u)| *exp (-(q (n+1) u/2)))*exp (u-q (n+1) u/2) := by
      rw [mul_assoc,←exp_add,show -(q (n+1) u/2)+(u-q (n+1) u/2)=u-q (n+1) u by ring]
      ring
    _ ≤ _ := mul_le_mul (poly_exp_half_bound P hq0) hfactor (exp_nonneg _) (decayMass_nonneg _)

theorem series_decay (P : ℝ[X]) :
    ∃ C : ℝ, 0≤C ∧ ∀ u≥0, |series 1 P u| ≤ C*exp (-u) := by
  have hs : Summable (fun n : ℕ=>exp (-((n+1:ℕ):ℝ))) := by
    have h := (Real.summable_pow_mul_exp_neg_nat_mul 0 (show (0:ℝ)<1 by norm_num)).comp_injective Nat.succ_injective
    simpa [Function.comp_def] using h
  let C := decayMass P * ∑' n : ℕ, exp (-((n+1:ℕ):ℝ))
  refine ⟨C,mul_nonneg (decayMass_nonneg _) (tsum_nonneg fun _=>exp_nonneg _),?_⟩
  intro u hu
  have hnom := hs.mul_left (decayMass P*exp (-u))
  have habs : Summable (fun n : ℕ=>|mode 1 P (n+1) u|) :=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun n=>by simpa [mul_assoc] using mode_decay P n hu) hnom
  unfold series
  calc
    _ ≤ ∑' n : ℕ, |mode 1 P (n+1) u| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun n : ℕ=>mode 1 P (n+1) u)
        (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ ∑' n : ℕ, (decayMass P*exp (-u))*exp (-((n+1:ℕ):ℝ)) :=
      habs.tsum_le_tsum (fun n=>by simpa [mul_assoc] using mode_decay P n hu) hnom
    _ = _ := by rw [tsum_mul_left]; dsimp [C]; ring

def momentP : ℕ → ℝ[X]
  | 0 => X*(C 2*X-C 3)
  | j+1 => step 1 (momentP j)

theorem phi_deriv_momentP (j : ℕ) :
    iteratedDeriv j phi = series 1 (momentP j) := by
  induction j with
  | zero => rw [iteratedDeriv_zero]; exact funext phi_eq_series
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun u => (series_deriv 1 (momentP j) u).deriv

theorem phi_deriv_decay (j : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ u≥0, |iteratedDeriv j phi u| ≤ C*exp (-u) := by
  rw [phi_deriv_momentP]
  exact series_decay (momentP j)

end
end ThetaConcavity
