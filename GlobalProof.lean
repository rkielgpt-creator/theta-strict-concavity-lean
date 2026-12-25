module

public import TransitionProof
public import CompactProof

@[expose] public section
namespace ThetaConcavity
open Real Filter Topology ThetaConcavity.ComplexAnalysis
noncomputable section

/-- On the nonnegative axis this is the original square-root parametrized
theta kernel; near zero the negative axis uses its analytic continuation. -/
def Sfull (t : ℝ) : ℝ := if 0≤t then S t else analyticS t

theorem Sfull_eventually_eq_S {t : ℝ} (ht : 0<t) :
    Sfull =ᶠ[𝓝 t] S := by
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact if_pos (le_of_lt hx)

theorem Sfull_eventually_eq_analyticS {t : ℝ} (ht : t<1/9) :
    Sfull =ᶠ[𝓝 t] analyticS := by
  filter_upwards [Iio_mem_nhds ht] with x hx
  by_cases h : 0≤x
  · rw [Sfull,if_pos h]
    exact (analyticS_eq_sqrt h hx).symm
  · exact if_neg h

theorem D3_eventually_eq {g h : ℝ→ℝ} {t : ℝ} (he : g =ᶠ[𝓝 t] h) :
    D3 g t = D3 h t := by
  unfold D3
  rw [he.eq_of_nhds,he.iteratedDeriv_eq 1,he.iteratedDeriv_eq 2,
    he.iteratedDeriv_eq 3,he.iteratedDeriv_eq 4]

theorem theta_global_D3_negative {t : ℝ} (ht : 0≤t) : D3 Sfull t<0 := by
  by_cases hc : t≤441/40000
  · rw [D3_eventually_eq (Sfull_eventually_eq_analyticS (by linarith))]
    exact CompactProof.compact_theta_negative ht hc
  have ht0 : 0<t := by linarith
  rw [D3_eventually_eq (Sfull_eventually_eq_S ht0)]
  by_cases hm : t≤1/16
  · exact transition_theta_negative (by linarith) hm
  · exact ray_theta_negative (by linarith)

end
end ThetaConcavity
