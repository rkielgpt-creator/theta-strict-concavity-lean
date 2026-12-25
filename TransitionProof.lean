module

public import TransitionSlice0
public import TransitionSlice1
public import TransitionSlice2
public import TransitionSlice3
public import TransitionSlice4
public import TransitionSlice5
public import TransitionSlice6
public import TransitionSlice7

@[expose] public section
namespace ThetaConcavity
open Real Transition
noncomputable section

theorem transition_normalized_negative {r : ℝ} (hr : 21/200≤r) (hr1 : r≤1/4) :
    hankel3 (A 0 r) (A 1 r) (A 2 r) (A 3 r) (A 4 r)<0 := by
  by_cases h0 : r≤2717/25600
  · exact slice0_negative hr h0
  by_cases h1 : r≤1373/12800
  · exact slice1_negative (by linarith) h1
  by_cases h2 : r≤701/6400
  · exact slice2_negative (by linarith) h2
  by_cases h3 : r≤73/640
  · exact slice3_negative (by linarith) h3
  by_cases h4 : r≤197/1600
  · exact slice4_negative (by linarith) h4
  by_cases h5 : r≤113/800
  · exact slice5_negative (by linarith) h5
  by_cases h6 : r≤71/400
  · exact slice6_negative (by linarith) h6
  exact slice7_negative (by linarith) hr1

theorem transition_theta_negative {t : ℝ} (ht : 441/40000≤t) (ht1 : t≤1/16) :
    D3 S t<0 := by
  have ht0 : 0<t := by linarith
  apply theta_normalized_sign ht0
  apply transition_normalized_negative
  · exact (Real.le_sqrt (by norm_num) ht0.le).2 (by nlinarith)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith⟩

end
end ThetaConcavity
