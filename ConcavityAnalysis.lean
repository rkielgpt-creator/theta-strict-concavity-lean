module

public import ThetaAnalysis
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace ThetaConcavity
open Real Set Filter
open scoped ContDiff Topology
noncomputable section

-- The smooth series infrastructure from the companion published theta paper,
-- DOI 10.5281/zenodo.21894000, is reused with the exact same kernel.
open ThetaLevelNine.Analysis in
theorem series_differentiable (a : ℝ) (P : Polynomial ℝ) : Differentiable ℝ (series a P) :=
  fun u => (series_deriv a P u).differentiableAt

open ThetaLevelNine.Analysis in
theorem series_contDiff_nat (a : ℝ) (P : Polynomial ℝ) (n : ℕ) : ContDiff ℝ n (series a P) := by
  induction n generalizing P with
  | zero => exact contDiff_zero.mpr (series_differentiable a P).continuous
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨series_differentiable a P, ?_, ?_⟩
    · intro hh; simp at hh
    · have h : deriv (series a P) = series a (step a P) := funext fun u => (series_deriv a P u).deriv
      rw [h]
      exact ih _

open ThetaLevelNine.Analysis in
theorem phi_contDiff : ContDiff ℝ ∞ phi := by
  rw [show phi = series 1 (Polynomial.X*(Polynomial.C 2*Polynomial.X-Polynomial.C 3)) from funext phi_eq_series]
  rw [contDiff_infty]
  exact fun n => series_contDiff_nat 1 _ n

-- The Euler derivative frame in equation (6).
def frame (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | n+1 => fun r => r*deriv (frame g n) r - (2*(n:ℝ))*frame g n r

theorem frame_smooth (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) : ContDiff ℝ ∞ (frame g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [frame]
    have hd : ContDiff ℝ ∞ (deriv (frame g n)) := (contDiff_infty_iff_deriv.mp ih).2
    exact (contDiff_id.mul hd).sub (contDiff_const.mul ih)


def frameScaled (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := frame g n (sqrt t) / (2*t)^n

theorem frameScaled_deriv (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (frameScaled g n) (frameScaled g (n+1) t) t := by
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hr : 0 < sqrt t := Real.sqrt_pos.2 ht
  have hr2 : (sqrt t)^2 = t := Real.sq_sqrt ht.le
  have H1 := (((frame_smooth g hg n).differentiable (by simp)) (sqrt t)).hasDerivAt.comp t hs
  have H2 := ((hasDerivAt_id t).const_mul (2:ℝ)).pow n
  have H := H1.div H2 (show ((fun x : ℝ => 2*x)^n) t ≠ 0 by change (2*t)^n ≠ 0; positivity)
  convert H using 1
  · rfl
  · simp only [frameScaled,frame,Function.comp_apply,Pi.pow_apply,Pi.div_apply,id_eq,mul_one]
    generalize frame g n (sqrt t) = a
    generalize deriv (frame g n) (sqrt t) = b
    cases n with
    | zero =>
      norm_num
      rw [← hr2,Real.sqrt_sq hr.le]
      field_simp [hr.ne']
    | succ k =>
      simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
      rw [← hr2,Real.sqrt_sq hr.le]
      field_simp [hr.ne'] <;> ring

theorem sqrt_frame_formula (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) {t : ℝ} (ht : 0<t) :
    iteratedDeriv n (fun u => g (sqrt u)) t = frameScaled g n t := by
  induction n generalizing t with
  | zero => simp [frameScaled,frame]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun u => g (sqrt u)) =ᶠ[𝓝 t] frameScaled g n := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hu
    rw [he.deriv_eq,(frameScaled_deriv g hg n ht).deriv]

end
end ThetaConcavity
