module

public import TuranTransitionBase
public import TuranRay

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

def turanShear0 : List RatCoeff := [
  ((2415819152617410587817/625000000000000000000),0,0),
  ((-7926227781442803/625000000000000),0,1),
  ((-4546086741/625000000),0,2),
  ((-609/625),0,3),
  ((29441887784901887708651/156250000000000000000),1,0),
  ((-8258116920556203/78125000000000),1,1),
  ((-7648246341/156250000),1,2),
  ((-64/25),1,3),
  ((305300103345012890896553/78125000000000000000),2,0),
  ((28004822227164147/19531250000000),2,1),
  ((36509839059/78125000),2,2),
  ((64/1),2,3),
  ((13766584198668724890849/305175781250000000),3,0),
  ((207200462784438597/9765625000000),3,1),
  ((1319661708/390625),3,2),
  ((3058098384221144514328553/9765625000000000000),4,0),
  ((1076751935337989997/9765625000000),4,1),
  ((114753192/15625),4,2),
  ((3249362642583803483750251/2441406250000000000),5,0),
  ((1646036884273608/6103515625),5,1),
  ((4247119310085316523674017/1220703125000000000),6,0),
  ((68584870178067/244140625),6,1),
  ((7979642953281002148751/1525878906250000),7,0),
  ((109310177442205508887/30517578125000),8,0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turanShear0_eq (x z : ℝ) :
    (p1 ((21/200)+x) ((4781383/1000000)*(1+4*x+8*x^2)+z))^2-
    p0 ((21/200)+x) ((4781383/1000000)*(1+4*x+8*x^2)+z)*p2 ((21/200)+x) ((4781383/1000000)*(1+4*x+8*x^2)+z)=polyEval turanShear0 x z := by
  norm_num [p0,p1,p2,polyEval,termEval,turanShear0] <;> ring
theorem turanShear0_numeric : (38652965623/10000000000)≤cornerLower turanShear0 (29/25600) (11/10000000) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turan_slice0_positive {r : ℝ} (hra : (21/200)≤r) (hrb : r≤(2717/25600)) : 0<(A 1 r)^2-A 0 r*A 2 r := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1/4 := by linarith
  obtain ⟨hq,hq1⟩ := transition_q_bounds hr hr1
  have exa := exp_scaling_bracket (x:=4*((21/200):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exb := exp_scaling_bracket (x:=4*((2717/25600):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exX := exp_scaling_bracket (x:=4*((29/25600):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  simp only [Nat.cast_one] at exa exb
  have hqaL : ((4781383/1000000):ℝ)≤π*exp (4*((21/200):ℝ)) := by
    calc
      _ ≤ (3.14159265358979323846:ℝ)*(expPartial ((4*((21/200):ℝ))/1) 25)^1 := by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]
      _ ≤ _ := mul_le_mul pi_bracket.1 exa.1 (by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]) Real.pi_pos.le
  have hqaU : π*exp (4*((21/200):ℝ))≤(2988364526361/625000000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((21/200):ℝ))/1) 25+expError ((4*((21/200):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exa.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hqbU : π*exp (4*((2717/25600):ℝ))≤(4803099/1000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((2717/25600):ℝ))/1) 25+expError ((4*((2717/25600):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exb.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hEX : exp (4*((29/25600):ℝ))≤(50227076581849/50000000000000) := exX.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial])
  have hZ : ((2988364526361/625000000000):ℝ)*exp (4*((29/25600):ℝ))-(4781383/1000000)*(1+4*((29/25600):ℝ)+8*((29/25600):ℝ)^2)≤(11/10000000) := by
    have hh := mul_le_mul_of_nonneg_left hEX (by norm_num : 0≤((2988364526361/625000000000):ℝ))
    linarith
  let x := r-((21/200):ℝ)
  let z := q 1 r-((4781383/1000000):ℝ)*(1+4*x+8*x^2)
  have hx : 0≤x := by dsimp [x];linarith
  have hxX : x≤(29/25600) := by dsimp [x];linarith
  have hrx : ((21/200):ℝ)+x=r := by dsimp [x];ring
  have hzq : ((4781383/1000000):ℝ)*(1+4*x+8*x^2)+z=q 1 r := by dsimp [z];ring
  have hzz := curve_envelope (ra:=((21/200):ℝ)) (by norm_num : 0≤((4781383/1000000):ℝ)) (by norm_num : ((4781383/1000000):ℝ)≤(2988364526361/625000000000)) hqaL hqaU hx hxX hZ
  rw [hrx] at hzz
  have hzz' : 0≤z ∧ z≤(11/10000000) := by simpa [z,q] using hzz
  have hQa : ((4781383/1000000):ℝ)≤q 1 r := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact hqaL.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le)
  have hqb : q 1 r≤(4803099/1000000) := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans hqbU
  have eeL := exp_scaling_bracket (x:=3*((4803099/1000000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have eeU := exp_scaling_bracket (x:=3*((4781383/1000000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have he := epsilon_interval hQa hqb (by norm_num : 0<((55223/25000000000):ℝ)) (by norm_num : 0<((235763/100000000000):ℝ))
    (eeL.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 4/((235763/100000000000):ℝ)≤(expPartial ((3*((4781383/1000000):ℝ))/32) 25)^32).trans eeU.1)
  have e8 := exp_scaling_bracket (x:=8*((4781383/1000000):ℝ)) (m:=64) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have h8 := omitted_exp_bound hQa (by norm_num : 0<((6105398090787315532216552473/250000000000000000000000000000000000000000000):ℝ))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 1/((6105398090787315532216552473/250000000000000000000000000000000000000000000):ℝ)≤(expPartial ((8*((4781383/1000000):ℝ))/64) 25)^64).trans e8.1)
  have hfirst := poly_corner_lower turanShear0 hx hzz'.1 (by push_cast; exact hxX : x≤(((29/25600):ℚ):ℝ)) (by push_cast; exact hzz'.2 : z≤(((11/10000000):ℚ):ℝ))
  rw [← turanShear0_eq,hrx,hzq] at hfirst
  have hnum := (Rat.cast_le (K:=ℝ)).2 turanShear0_numeric
  push_cast at hnum
  have hpos := hnum.trans hfirst
  have u0 : |p0 r (q 1 r)|≤(6303099/500000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs0_eval] at hh
    apply (by simpa using hh : |p0 r (q 1 r)|≤localMajor (localWeight (2717/25600) (4803099/1000000) 1) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have u0' : |p 0 r (4*q 1 r)|≤(5178099/125000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs0_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 0 r (4*q 1 r)|≤localMajor (localWeight (2717/25600) (4803099/1000000) 2) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have v0 : |rho 0 r|≤(1724287/50000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have e0 : |A 0 r-p0 r (q 1 r)|≤(4883216619872287/50000000000000000000) := by
    have hh := first_mode_error he.2 u0' v0
    exact hh.trans (by norm_num)
  have hA0 : |A 0 r|≤(630314783216619872287/50000000000000000000) := by
    rw [show A 0 r=(A 0 r-p0 r (q 1 r))+p0 r (q 1 r) by ring]
    linarith [abs_add_le (A 0 r-p0 r (q 1 r)) (p0 r (q 1 r))]
  have hB0 : |p0 r (q 1 r)|≤(630314783216619872287/50000000000000000000) := u0.trans (by norm_num)
  have u1 : |p1 r (q 1 r)|≤(36472652459/1000000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs1_eval] at hh
    apply (by simpa using hh : |p1 r (q 1 r)|≤localMajor (localWeight (2717/25600) (4803099/1000000) 1) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have u1' : |p 1 r (4*q 1 r)|≤(37616665051/100000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs1_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 1 r (4*q 1 r)|≤localMajor (localWeight (2717/25600) (4803099/1000000) 2) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have v1 : |rho 1 r|≤(54612211/20000000000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have e1 : |A 1 r-p1 r (q 1 r)|≤(17737235659450037/20000000000000000000) := by
    have hh := first_mode_error he.2 u1' v1
    exact hh.trans (by norm_num)
  have hA1 : |A 1 r|≤(729470786415659450037/20000000000000000000) := by
    rw [show A 1 r=(A 1 r-p1 r (q 1 r))+p1 r (q 1 r) by ring]
    linarith [abs_add_le (A 1 r-p1 r (q 1 r)) (p1 r (q 1 r))]
  have hB1 : |p1 r (q 1 r)|≤(729470786415659450037/20000000000000000000) := u1.trans (by norm_num)
  have u2 : |p2 r (q 1 r)|≤(4791281803/31250000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs2_eval] at hh
    apply (by simpa using hh : |p2 r (q 1 r)|≤localMajor (localWeight (2717/25600) (4803099/1000000) 1) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have u2' : |p 2 r (4*q 1 r)|≤(3935966598257/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs2_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 2 r (4*q 1 r)|≤localMajor (localWeight (2717/25600) (4803099/1000000) 2) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have v2 : |rho 2 r|≤(22159707907/100000000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have e2 : |A 2 r-p2 r (q 1 r)|≤(463977657632286499/50000000000000000000) := by
    have hh := first_mode_error he.2 u2' v2
    exact hh.trans (by norm_num)
  have hA2 : |A 2 r|≤(7666514862457632286499/50000000000000000000) := by
    rw [show A 2 r=(A 2 r-p2 r (q 1 r))+p2 r (q 1 r) by ring]
    linarith [abs_add_le (A 2 r-p2 r (q 1 r)) (p2 r (q 1 r))]
  have hB2 : |p2 r (q 1 r)|≤(7666514862457632286499/50000000000000000000) := u2.trans (by norm_num)
  have h01 := abs_le.mp (pair_error (A 0 r) (A 2 r) (p0 r (q 1 r)) (p2 r (q 1 r)) _ _ _ _ hA0 hA2 hB0 hB2 e0 e2)
  have h11 := abs_le.mp (pair_error (A 1 r) (A 1 r) (p1 r (q 1 r)) (p1 r (q 1 r)) _ _ _ _ hA1 hA1 hB1 hB1 e1 e1)
  nlinarith only [h01.2,h11.1,hpos]

end
end ThetaConcavity.Transition
