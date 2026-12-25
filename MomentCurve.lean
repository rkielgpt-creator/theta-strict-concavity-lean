module
public import MomentKernelAlgebra
public import TuranGlobal
@[expose] public section
namespace ThetaConcavity
open Real Set Filter Matrix
open scoped Topology
noncomputable section

def momentV (t : ℝ) := -iteratedDeriv 1 S t/S t
def momentW (t : ℝ) := -iteratedDeriv 2 S t/S t

theorem S_turan_positive {t : ℝ} (ht : 0<t) : 0<turan S t := by
  rw [←turan_eventually_eq (Sfull_eventually_eq_S ht)]
  exact theta_turan_global_positive ht.le

theorem momentV_derivative {t : ℝ} (ht : 0<t) :
    HasDerivAt momentV (turan S t/(S t)^2) t := by
  have h0 := iterated_hasDerivAt_positive S_contDiffOn_positive (k:=0) (by decide) ht
  rw [iteratedDeriv_zero] at h0
  have h1 := iterated_hasDerivAt_positive S_contDiffOn_positive (k:=1) (by decide) ht
  have h := h1.neg.div h0 (S_pos t).ne'
  convert h using 1
  · rfl
  · unfold turan
    simp only [Pi.neg_apply]
    ring

theorem momentW_derivative {t : ℝ} (ht : 0<t) :
    HasDerivAt momentW (deriv (turan S) t/(S t)^2) t := by
  have h0 := iterated_hasDerivAt_positive S_contDiffOn_positive (k:=0) (by decide) ht
  rw [iteratedDeriv_zero] at h0
  have h2 := iterated_hasDerivAt_positive S_contDiffOn_positive (k:=2) (by decide) ht
  have h := h2.neg.div h0 (S_pos t).ne'
  convert h using 1
  · rfl
  · rw [(turan_deriv S_contDiffOn_positive ht).deriv]
    norm_num
    ring

theorem momentV_deriv_pos {t : ℝ} (ht : 0<t) : 0<deriv momentV t := by
  rw [(momentV_derivative ht).deriv]
  exact div_pos (S_turan_positive ht) (sq_pos_of_pos (S_pos _))

theorem moment_ratio_eq {t : ℝ} (ht : 0<t) :
    deriv momentW t/deriv momentV t = deriv (fun x => log (turan S x)) t := by
  rw [(momentV_derivative ht).deriv,(momentW_derivative ht).deriv]
  have h := (turan_deriv S_contDiffOn_positive ht).log (S_turan_positive ht).ne'
  rw [h.deriv,(turan_deriv S_contDiffOn_positive ht).deriv]
  field_simp [(S_pos t).ne',(S_turan_positive ht).ne']

theorem moment_ratio_derivative_neg {t : ℝ} (ht : 0<t) :
    deriv (fun x => deriv momentW x/deriv momentV x) t < 0 := by
  have he : (fun x => deriv momentW x/deriv momentV x) =ᶠ[𝓝 t]
      deriv (fun x => log (turan S x)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact moment_ratio_eq hx
  rw [he.deriv_eq]
  have h := theta_strict_log_concavity ht
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] at h
  exact h

theorem moment_ratio_antitone :
    StrictAntiOn (fun x => deriv momentW x/deriv momentV x) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · intro x hx
    exact (differentiableAt_of_deriv_ne_zero (moment_ratio_derivative_neg hx).ne).continuousAt.continuousWithinAt
  · intro x hx
    exact moment_ratio_derivative_neg (interior_subset hx)

theorem actual_moment_curve_det_negative {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    (!![1,1,1;momentV a,momentV b,momentV c;momentW a,momentW b,momentW c] :
      Matrix (Fin 3) (Fin 3) ℝ).det<0 := by
  apply ordered_curve_determinant_negative momentV momentW
  · intro t ht
    exact (momentV_derivative ht).differentiableAt.differentiableWithinAt
  · intro t ht
    exact (momentW_derivative ht).differentiableAt.differentiableWithinAt
  · exact fun _ ht => momentV_deriv_pos ht
  · exact moment_ratio_antitone
  · exact ha
  · exact hab
  · exact hbc

end
end ThetaConcavity
