module

public import TransitionRow1
public import TransitionFinalize

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem slice1_negative {r : ℝ} (hra : (2717/25600)≤r) (hrb : r≤(1373/12800)) : hankel3 (A 0 r) (A 1 r) (A 2 r) (A 3 r) (A 4 r) < 0 := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1/4 := by linarith
  obtain ⟨hq,hq1⟩ := transition_q_bounds hr hr1
  have exa := exp_scaling_bracket (x:=4*((2717/25600):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exb := exp_scaling_bracket (x:=4*((1373/12800):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exX := exp_scaling_bracket (x:=4*((29/25600):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  simp only [Nat.cast_one] at exa exb
  have hqaL : ((2401549/500000):ℝ)≤π*exp (4*((2717/25600):ℝ)) := by
    calc
      _ ≤ (3.14159265358979323846:ℝ)*(expPartial ((4*((2717/25600):ℝ))/1) 25)^1 := by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]
      _ ≤ _ := mul_le_mul pi_bracket.1 exa.1 (by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]) Real.pi_pos.le
  have hqaU : π*exp (4*((2717/25600):ℝ))≤(480309804544043/100000000000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((2717/25600):ℝ))/1) 25+expError ((4*((2717/25600):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exa.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hqbU : π*exp (4*((1373/12800):ℝ))≤(301557/62500) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((1373/12800):ℝ))/1) 25+expError ((4*((1373/12800):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exb.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hEX : exp (4*((29/25600):ℝ))≤(50227076581849/50000000000000) := exX.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial])
  have hZ : ((480309804544043/100000000000000):ℝ)*exp (4*((29/25600):ℝ))-(2401549/500000)*(1+4*((29/25600):ℝ)+8*((29/25600):ℝ)^2)≤(11/10000000) := by
    have hh := mul_le_mul_of_nonneg_left hEX (by norm_num : 0≤((480309804544043/100000000000000):ℝ))
    linarith
  let x := r-((2717/25600):ℝ)
  let z := q 1 r-((2401549/500000):ℝ)*(1+4*x+8*x^2)
  have hx : 0≤x := by dsimp [x];linarith
  have hxX : x≤(29/25600) := by dsimp [x];linarith
  have hrx : ((2717/25600):ℝ)+x=r := by dsimp [x];ring
  have hzq : ((2401549/500000):ℝ)*(1+4*x+8*x^2)+z=q 1 r := by dsimp [z];ring
  have hzz := curve_envelope (ra:=((2717/25600):ℝ)) (by norm_num : 0≤((2401549/500000):ℝ)) (by norm_num : ((2401549/500000):ℝ)≤(480309804544043/100000000000000)) hqaL hqaU hx hxX hZ
  rw [hrx] at hzz
  have hzz' : 0≤z ∧ z≤(11/10000000) := by simpa [z,q] using hzz
  have hQa : ((2401549/500000):ℝ)≤q 1 r := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact hqaL.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le)
  have hqb : q 1 r≤(301557/62500) := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans hqbU
  have eeL := exp_scaling_bracket (x:=3*((301557/62500):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have eeU := exp_scaling_bracket (x:=3*((2401549/500000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have he := epsilon_interval hQa hqb (by norm_num : 0<((2069/1000000000):ℝ)) (by norm_num : 0<((110447/50000000000):ℝ))
    (eeL.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 4/((110447/50000000000):ℝ)≤(expPartial ((3*((2401549/500000):ℝ))/32) 25)^32).trans eeU.1)
  have e8 := exp_scaling_bracket (x:=8*((2401549/500000):ℝ)) (m:=64) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have h8 := omitted_exp_bound hQa (by norm_num : 0<((5131783772967572766694113849/250000000000000000000000000000000000000000000):ℝ))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 1/((5131783772967572766694113849/250000000000000000000000000000000000000000000):ℝ)≤(expPartial ((8*((2401549/500000):ℝ))/64) 25)^64).trans e8.1)
  have hH := shear1_H_bounds x z hx hxX hzz'.1 hzz'.2
  rw [hrx,hzq] at hH
  have hT1 := shear1_T1_bounds x z hx hxX hzz'.1 hzz'.2
  rw [hrx,hzq] at hT1
  have hT2 := shear1_T2_bounds x z hx hxX hzz'.1 hzz'.2
  rw [hrx,hzq] at hT2
  have hT3 := shear1_T3_bounds x z hx hxX hzz'.1 hzz'.2
  rw [hrx,hzq] at hT3
  have hbase := expanded_det_upper he hH.2 hT1 hT2 hT3
  have hb : two_mode r (q 1 r) (epsilon r) ≤ (-331443254148363538028964494918216256500817/1250000000000000000000000000000000000000000) := hbase.trans (by norm_num [Interval.mul])
  have u0 : |twoTerm 0 r|≤(20100157719/1000000000) := by
    apply (two_mode_abs coeffs0 0 hr hr1 (by linarith : 0≤q 1 r) hq1 he.2 (fun x y => by simpa [p] using coeffs0_eval x y)).trans
    norm_num [transMajor,transWeight,coeffs0]
  have v0 : |rho 0 r|≤(2898637/100000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have a0 := trans_mode_abs u0 v0
  have e0 : |A 0 r-twoTerm 0 r|≤(2898637/100000000000000000000) := by rw [trans_mode_error];exact v0
  have w0 : |twoTerm 0 r|≤((20100157719/1000000000):ℝ)+(2898637/100000000000000000000) := u0.trans (by norm_num)
  have u1 : |twoTerm 1 r|≤(107042871103/500000000) := by
    apply (two_mode_abs coeffs1 1 hr hr1 (by linarith : 0≤q 1 r) hq1 he.2 (fun x y => by simpa [p] using coeffs1_eval x y)).trans
    norm_num [transMajor,transWeight,coeffs1]
  have v1 : |rho 1 r|≤(229516613/100000000000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have a1 := trans_mode_abs u1 v1
  have e1 : |A 1 r-twoTerm 1 r|≤(229516613/100000000000000000000) := by rw [trans_mode_error];exact v1
  have w1 : |twoTerm 1 r|≤((107042871103/500000000):ℝ)+(229516613/100000000000000000000) := u1.trans (by norm_num)
  have u2 : |twoTerm 2 r|≤(2668819204653/1000000000) := by
    apply (two_mode_abs coeffs2 2 hr hr1 (by linarith : 0≤q 1 r) hq1 he.2 (fun x y => by simpa [p] using coeffs2_eval x y)).trans
    norm_num [transMajor,transWeight,coeffs2]
  have v2 : |rho 2 r|≤(18625948343/100000000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have a2 := trans_mode_abs u2 v2
  have e2 : |A 2 r-twoTerm 2 r|≤(18625948343/100000000000000000000) := by rw [trans_mode_error];exact v2
  have w2 : |twoTerm 2 r|≤((2668819204653/1000000000):ℝ)+(18625948343/100000000000000000000) := u2.trans (by norm_num)
  have u3 : |twoTerm 3 r|≤(1188822580513/31250000) := by
    apply (two_mode_abs coeffs3 3 hr hr1 (by linarith : 0≤q 1 r) hq1 he.2 (fun x y => by simpa [p] using coeffs3_eval x y)).trans
    norm_num [transMajor,transWeight,coeffs3]
  have v3 : |rho 3 r|≤(1548077703443/100000000000000000000) := by
    apply (rho_bound coeffs3 3 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs3_eval x y) coeffs3_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs3]
  have a3 := trans_mode_abs u3 v3
  have e3 : |A 3 r-twoTerm 3 r|≤(1548077703443/100000000000000000000) := by rw [trans_mode_error];exact v3
  have w3 : |twoTerm 3 r|≤((1188822580513/31250000):ℝ)+(1548077703443/100000000000000000000) := u3.trans (by norm_num)
  have u4 : |twoTerm 4 r|≤(76235710635301/125000000) := by
    apply (two_mode_abs coeffs4 4 hr hr1 (by linarith : 0≤q 1 r) hq1 he.2 (fun x y => by simpa [p] using coeffs4_eval x y)).trans
    norm_num [transMajor,transWeight,coeffs4]
  have v4 : |rho 4 r|≤(131687331537351/100000000000000000000) := by
    apply (rho_bound coeffs4 4 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs4_eval x y) coeffs4_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs4]
  have a4 := trans_mode_abs u4 v4
  have e4 : |A 4 r-twoTerm 4 r|≤(131687331537351/100000000000000000000) := by rw [trans_mode_error];exact v4
  have w4 : |twoTerm 4 r|≤((76235710635301/125000000):ℝ)+(131687331537351/100000000000000000000) := u4.trans (by norm_num)
  have d0 := Interval.triple_error (A 0 r) (A 2 r) (A 4 r)
    (twoTerm 0 r) (twoTerm 2 r) (twoTerm 4 r)
    ((20100157719/1000000000)+(2898637/100000000000000000000)) ((2668819204653/1000000000)+(18625948343/100000000000000000000)) ((76235710635301/125000000)+(131687331537351/100000000000000000000))
    (2898637/100000000000000000000) (18625948343/100000000000000000000) (131687331537351/100000000000000000000) a0 a2 a4 w0 w2 w4 e0 e2 e4
  have d0' := abs_le.mp d0
  have d1 := Interval.triple_error (A 1 r) (A 2 r) (A 3 r)
    (twoTerm 1 r) (twoTerm 2 r) (twoTerm 3 r)
    ((107042871103/500000000)+(229516613/100000000000000000000)) ((2668819204653/1000000000)+(18625948343/100000000000000000000)) ((1188822580513/31250000)+(1548077703443/100000000000000000000))
    (229516613/100000000000000000000) (18625948343/100000000000000000000) (1548077703443/100000000000000000000) a1 a2 a3 w1 w2 w3 e1 e2 e3
  have d1' := abs_le.mp d1
  have d2 := Interval.triple_error (A 0 r) (A 3 r) (A 3 r)
    (twoTerm 0 r) (twoTerm 3 r) (twoTerm 3 r)
    ((20100157719/1000000000)+(2898637/100000000000000000000)) ((1188822580513/31250000)+(1548077703443/100000000000000000000)) ((1188822580513/31250000)+(1548077703443/100000000000000000000))
    (2898637/100000000000000000000) (1548077703443/100000000000000000000) (1548077703443/100000000000000000000) a0 a3 a3 w0 w3 w3 e0 e3 e3
  have d2' := abs_le.mp d2
  have d3 := Interval.triple_error (A 1 r) (A 1 r) (A 4 r)
    (twoTerm 1 r) (twoTerm 1 r) (twoTerm 4 r)
    ((107042871103/500000000)+(229516613/100000000000000000000)) ((107042871103/500000000)+(229516613/100000000000000000000)) ((76235710635301/125000000)+(131687331537351/100000000000000000000))
    (229516613/100000000000000000000) (229516613/100000000000000000000) (131687331537351/100000000000000000000) a1 a1 a4 w1 w1 w4 e1 e1 e4
  have d3' := abs_le.mp d3
  have d4 := Interval.triple_error (A 2 r) (A 2 r) (A 2 r)
    (twoTerm 2 r) (twoTerm 2 r) (twoTerm 2 r)
    ((2668819204653/1000000000)+(18625948343/100000000000000000000)) ((2668819204653/1000000000)+(18625948343/100000000000000000000)) ((2668819204653/1000000000)+(18625948343/100000000000000000000))
    (18625948343/100000000000000000000) (18625948343/100000000000000000000) (18625948343/100000000000000000000) a2 a2 a2 w2 w2 w2 e2 e2 e2
  have d4' := abs_le.mp d4
  simp [two_mode,hankel3,Matrix.det_fin_three] at hb ⊢

  simp only [twoTerm,p] at d0' d1' d2' d3' d4'
  linarith only [hb,d0'.1,d0'.2,d1'.1,d1'.2,d2'.1,d2'.2,d3'.1,d3'.2,d4'.1,d4'.2]

end
end ThetaConcavity.Transition
