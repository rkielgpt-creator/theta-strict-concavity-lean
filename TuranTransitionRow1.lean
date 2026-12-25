module

public import TuranTransitionBase
public import TuranRay

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

def turanShear1 : List RatCoeff := [
  ((5227317422042459190508061/1280000000000000000000000),0,0),
  ((-32767590664501740333/2560000000000000000),0,1),
  ((-37522353886017/5120000000000),0,2),
  ((-10006711/10240000),0,3),
  ((63185512707545204431046583/320000000000000000000000),1,0),
  ((-32760298048015353933/320000000000000000),1,1),
  ((-61283229998817/1280000000000),1,2),
  ((-483/200),1,3),
  ((649813306796863275684286949/160000000000000000000000),2,0),
  ((120339252002072722467/80000000000000000),2,1),
  ((306145842628383/640000000000),2,2),
  ((64/1),2,3),
  ((232645001629610169912188261/5000000000000000000000),3,0),
  ((868158624944750565267/40000000000000000),3,1),
  ((42629896299/12500000),3,2),
  ((6420417814812091130313650949/20000000000000000000000),4,0),
  ((4478398657097499390867/40000000000000000),4,1),
  ((115274352/15625),4,2),
  ((6792610610525128429974865783/5000000000000000000000),5,0),
  ((213112586735466351/781250000000),5,1),
  ((8850815980273146262094862461/2500000000000000000000),6,0),
  ((69209251192812/244140625),6,1),
  ((259245124116842275012833/48828125000000000),7,0),
  ((13850783999403872149/3814697265625),8,0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turanShear1_eq (x z : ℝ) :
    (p1 ((2717/25600)+x) ((2401549/500000)*(1+4*x+8*x^2)+z))^2-
    p0 ((2717/25600)+x) ((2401549/500000)*(1+4*x+8*x^2)+z)*p2 ((2717/25600)+x) ((2401549/500000)*(1+4*x+8*x^2)+z)=polyEval turanShear1 x z := by
  norm_num [p0,p1,p2,polyEval,termEval,turanShear1] <;> ring
theorem turanShear1_numeric : (8167655057/2000000000)≤cornerLower turanShear1 (29/25600) (11/10000000) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turan_slice1_positive {r : ℝ} (hra : (2717/25600)≤r) (hrb : r≤(1373/12800)) : 0<(A 1 r)^2-A 0 r*A 2 r := by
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
  have hfirst := poly_corner_lower turanShear1 hx hzz'.1 (by push_cast; exact hxX : x≤(((29/25600):ℚ):ℝ)) (by push_cast; exact hzz'.2 : z≤(((11/10000000):ℚ):ℝ))
  rw [← turanShear1_eq,hrx,hzq] at hfirst
  have hnum := (Rat.cast_le (K:=ℝ)).2 turanShear1_numeric
  push_cast at hnum
  have hpos := hnum.trans hfirst
  have u0 : |p0 r (q 1 r)|≤(395307/31250) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs0_eval] at hh
    apply (by simpa using hh : |p0 r (q 1 r)|≤localMajor (localWeight (1373/12800) (301557/62500) 1) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have u0' : |p 0 r (4*q 1 r)|≤(649989/15625) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs0_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 0 r (4*q 1 r)|≤localMajor (localWeight (1373/12800) (301557/62500) 2) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have v0 : |rho 0 r|≤(2898637/100000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have e0 : |A 0 r-p0 r (q 1 r)|≤(9189034893522637/100000000000000000000) := by
    have hh := first_mode_error he.2 u0' v0
    exact hh.trans (by norm_num)
  have hA0 : |A 0 r|≤(1264991589034893522637/100000000000000000000) := by
    rw [show A 0 r=(A 0 r-p0 r (q 1 r))+p0 r (q 1 r) by ring]
    linarith [abs_add_le (A 0 r-p0 r (q 1 r)) (p0 r (q 1 r))]
  have hB0 : |p0 r (q 1 r)|≤(1264991589034893522637/100000000000000000000) := u0.trans (by norm_num)
  have u1 : |p1 r (q 1 r)|≤(9278089507/250000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs1_eval] at hh
    apply (by simpa using hh : |p1 r (q 1 r)|≤localMajor (localWeight (1373/12800) (301557/62500) 1) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have u1' : |p 1 r (4*q 1 r)|≤(191672985183/500000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs1_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 1 r (4*q 1 r)|≤localMajor (localWeight (1373/12800) (301557/62500) 2) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have v1 : |rho 1 r|≤(229516613/100000000000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have e1 : |A 1 r-p1 r (q 1 r)|≤(84678825007543817/100000000000000000000) := by
    have hh := first_mode_error he.2 u1' v1
    exact hh.trans (by norm_num)
  have hA1 : |A 1 r|≤(3711320481625007543817/100000000000000000000) := by
    rw [show A 1 r=(A 1 r-p1 r (q 1 r))+p1 r (q 1 r) by ring]
    linarith [abs_add_le (A 1 r-p1 r (q 1 r)) (p1 r (q 1 r))]
  have hB1 : |p1 r (q 1 r)|≤(3711320481625007543817/100000000000000000000) := u1.trans (by norm_num)
  have u2 : |p2 r (q 1 r)|≤(157650877173/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs2_eval] at hh
    apply (by simpa using hh : |p2 r (q 1 r)|≤localMajor (localWeight (1373/12800) (301557/62500) 1) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have u2' : |p 2 r (4*q 1 r)|≤(6502832289/1600000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs2_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 2 r (4*q 1 r)|≤localMajor (localWeight (1373/12800) (301557/62500) 2) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have v2 : |rho 2 r|≤(18625948343/100000000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have e2 : |A 2 r-p2 r (q 1 r)|≤(897772915904927093/100000000000000000000) := by
    have hh := first_mode_error he.2 u2' v2
    exact hh.trans (by norm_num)
  have hA2 : |A 2 r|≤(15765985490215904927093/100000000000000000000) := by
    rw [show A 2 r=(A 2 r-p2 r (q 1 r))+p2 r (q 1 r) by ring]
    linarith [abs_add_le (A 2 r-p2 r (q 1 r)) (p2 r (q 1 r))]
  have hB2 : |p2 r (q 1 r)|≤(15765985490215904927093/100000000000000000000) := u2.trans (by norm_num)
  have h01 := abs_le.mp (pair_error (A 0 r) (A 2 r) (p0 r (q 1 r)) (p2 r (q 1 r)) _ _ _ _ hA0 hA2 hB0 hB2 e0 e2)
  have h11 := abs_le.mp (pair_error (A 1 r) (A 1 r) (p1 r (q 1 r)) (p1 r (q 1 r)) _ _ _ _ hA1 hA1 hB1 hB1 e1 e1)
  nlinarith only [h01.2,h11.1,hpos]

end
end ThetaConcavity.Transition
