module
public import GlobalProof
public import TuranTransitionRow0
public import TuranTransitionRow1
public import TuranTransitionRow2
public import TuranTransitionRow3
public import TuranTransitionRow4
public import TuranTransitionRow5
public import TuranTransitionRow6
public import TuranTransitionRow7
@[expose] public section
namespace ThetaConcavity
open Real Filter Topology Transition ThetaConcavity.ComplexAnalysis
noncomputable section

theorem transition_turan_normalized_positive {r : ℝ} (hr : 21/200≤r) (hr1 : r≤1/4) :
    0<(A 1 r)^2-A 0 r*A 2 r := by
  by_cases h0 : r≤2717/25600
  · exact turan_slice0_positive hr h0
  by_cases h1 : r≤1373/12800
  · exact turan_slice1_positive (by linarith) h1
  by_cases h2 : r≤701/6400
  · exact turan_slice2_positive (by linarith) h2
  by_cases h3 : r≤73/640
  · exact turan_slice3_positive (by linarith) h3
  by_cases h4 : r≤197/1600
  · exact turan_slice4_positive (by linarith) h4
  by_cases h5 : r≤113/800
  · exact turan_slice5_positive (by linarith) h5
  by_cases h6 : r≤71/400
  · exact turan_slice6_positive (by linarith) h6
  exact turan_slice7_positive (by linarith) hr1

theorem transition_turan_positive {t : ℝ} (ht : 441/40000≤t) (ht1 : t≤1/16) :
    0<turan S t := by
  have ht0 : 0<t := by linarith
  apply turan_normalized_sign ht0
  apply transition_turan_normalized_positive
  · exact (Real.le_sqrt (by norm_num) ht0.le).2 (by nlinarith)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith⟩

theorem turan_eventually_eq {g h : ℝ→ℝ} {t : ℝ} (he : g =ᶠ[𝓝 t] h) :
    turan g t = turan h t := by
  unfold turan
  rw [he.eq_of_nhds,he.iteratedDeriv_eq 1,he.iteratedDeriv_eq 2]

theorem theta_turan_global_positive {t : ℝ} (ht : 0≤t) :
    0<turan Sfull t := by
  by_cases hc : t≤441/40000
  · rw [turan_eventually_eq (Sfull_eventually_eq_analyticS (by linarith))]
    exact turan_compact_positive ht hc
  have ht0 : 0<t := by linarith
  rw [turan_eventually_eq (Sfull_eventually_eq_S ht0)]
  by_cases hm : t≤1/16
  · exact transition_turan_positive (by linarith) hm
  · exact turan_ray_positive (by linarith)

/-- Theorem 1.1 of the published paper, including positivity of its Turán function. -/
theorem theta_strict_log_concavity {t : ℝ} (ht : 0<t) :
    iteratedDeriv 2 (fun y => log (turan S y)) t<0 := by
  have h := Sfull_eventually_eq_S ht
  have hF := theta_turan_global_positive ht.le
  have hD := theta_global_D3_negative ht.le
  rw [turan_eventually_eq h] at hF
  rw [D3_eventually_eq h] at hD
  rw [log_turan_second S_contDiffOn_positive ht hF]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (S_pos _) hD) (pow_pos hF _)

end
end ThetaConcavity
