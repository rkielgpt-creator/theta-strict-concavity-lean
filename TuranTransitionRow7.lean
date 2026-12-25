module

public import TuranTransitionBase
public import TuranRay

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

def turanShear7 : List RatCoeff := [
  ((167780644108014045986951/2500000000000000000000),0,0),
  ((-3462567201454857/2500000000000000),0,1),
  ((-17318850867/2500000000),0,2),
  ((-2059/2500),0,3),
  ((1367088527435850377527053/625000000000000000000),1,0),
  ((198958653205843443/312500000000000),1,1),
  ((50942783733/625000000),1,2),
  ((168/25),1,3),
  ((9725167050929692795499759/312500000000000000000),2,0),
  ((835825040221756743/78125000000000),2,1),
  ((444954678333/312500000),2,2),
  ((64/1),2,3),
  ((1255373899898051453540713/4882812500000000000),3,0),
  ((2906508203762198343/39062500000000),3,1),
  ((2319559473/390625),3,2),
  ((52863918092535126312921759/39062500000000000000),4,0),
  ((10838520099810771543/39062500000000),4,1),
  ((153359304/15625),4,2),
  ((45501466972249389383816653/9765625000000000000),5,0),
  ((27071436579497583/48828125000),5,1),
  ((50552339074598097453364151/4882812500000000000),6,0),
  ((122495188142523/244140625),6,1),
  ((83753254886118444541131/6103515625000000),7,0),
  ((260913566623421945611/30517578125000),8,0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turanShear7_eq (x z : ℝ) :
    (p1 ((71/400)+x) ((6389971/1000000)*(1+4*x+8*x^2)+z))^2-
    p0 ((71/400)+x) ((6389971/1000000)*(1+4*x+8*x^2)+z)*p2 ((71/400)+x) ((6389971/1000000)*(1+4*x+8*x^2)+z)=polyEval turanShear7 x z := by
  norm_num [p0,p1,p2,polyEval,termEval,turanShear7] <;> ring
theorem turanShear7_numeric : (167670187067/2500000000)≤cornerLower turanShear7 (29/400) (139867/5000000) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turan_slice7_positive {r : ℝ} (hra : (71/400)≤r) (hrb : r≤(1/4)) : 0<(A 1 r)^2-A 0 r*A 2 r := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1/4 := by linarith
  obtain ⟨hq,hq1⟩ := transition_q_bounds hr hr1
  have exa := exp_scaling_bracket (x:=4*((71/400):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exb := exp_scaling_bracket (x:=4*((1/4):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exX := exp_scaling_bracket (x:=4*((29/400):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  simp only [Nat.cast_one] at exa exb
  have hqaL : ((6389971/1000000):ℝ)≤π*exp (4*((71/400):ℝ)) := by
    calc
      _ ≤ (3.14159265358979323846:ℝ)*(expPartial ((4*((71/400):ℝ))/1) 25)^1 := by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]
      _ ≤ _ := mul_le_mul pi_bracket.1 exa.1 (by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]) Real.pi_pos.le
  have hqaU : π*exp (4*((71/400):ℝ))≤(638997199563049/100000000000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((71/400):ℝ))/1) 25+expError ((4*((71/400):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exa.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hqbU : π*exp (4*((1/4):ℝ))≤(1707947/200000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((1/4):ℝ))/1) 25+expError ((4*((1/4):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exb.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hEX : exp (4*((29/400):ℝ))≤(33410687200637/25000000000000) := exX.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial])
  have hZ : ((638997199563049/100000000000000):ℝ)*exp (4*((29/400):ℝ))-(6389971/1000000)*(1+4*((29/400):ℝ)+8*((29/400):ℝ)^2)≤(139867/5000000) := by
    have hh := mul_le_mul_of_nonneg_left hEX (by norm_num : 0≤((638997199563049/100000000000000):ℝ))
    linarith
  let x := r-((71/400):ℝ)
  let z := q 1 r-((6389971/1000000):ℝ)*(1+4*x+8*x^2)
  have hx : 0≤x := by dsimp [x];linarith
  have hxX : x≤(29/400) := by dsimp [x];linarith
  have hrx : ((71/400):ℝ)+x=r := by dsimp [x];ring
  have hzq : ((6389971/1000000):ℝ)*(1+4*x+8*x^2)+z=q 1 r := by dsimp [z];ring
  have hzz := curve_envelope (ra:=((71/400):ℝ)) (by norm_num : 0≤((6389971/1000000):ℝ)) (by norm_num : ((6389971/1000000):ℝ)≤(638997199563049/100000000000000)) hqaL hqaU hx hxX hZ
  rw [hrx] at hzz
  have hzz' : 0≤z ∧ z≤(139867/5000000) := by simpa [z,q] using hzz
  have hQa : ((6389971/1000000):ℝ)≤q 1 r := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact hqaL.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le)
  have hqb : q 1 r≤(1707947/200000) := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans hqbU
  have eeL := exp_scaling_bracket (x:=3*((1707947/200000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have eeU := exp_scaling_bracket (x:=3*((6389971/1000000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have he := epsilon_interval hQa hqb (by norm_num : 0<((1/50000000000):ℝ)) (by norm_num : 0<((1891/100000000000):ℝ))
    (eeL.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 4/((1891/100000000000):ℝ)≤(expPartial ((3*((6389971/1000000):ℝ))/32) 25)^32).trans eeU.1)
  have e8 := exp_scaling_bracket (x:=8*((6389971/1000000):ℝ)) (m:=64) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have h8 := omitted_exp_bound hQa (by norm_num : 0<((15736453040460854347999/250000000000000000000000000000000000000000000):ℝ))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 1/((15736453040460854347999/250000000000000000000000000000000000000000000):ℝ)≤(expPartial ((8*((6389971/1000000):ℝ))/64) 25)^64).trans e8.1)
  have hfirst := poly_corner_lower turanShear7 hx hzz'.1 (by push_cast; exact hxX : x≤(((29/400):ℚ):ℝ)) (by push_cast; exact hzz'.2 : z≤(((139867/5000000):ℚ):ℝ))
  rw [← turanShear7_eq,hrx,hzq] at hfirst
  have hnum := (Rat.cast_le (K:=ℝ)).2 turanShear7_numeric
  push_cast at hnum
  have hpos := hnum.trans hfirst
  have u0 : |p0 r (q 1 r)|≤(2007947/100000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs0_eval] at hh
    apply (by simpa using hh : |p0 r (q 1 r)|≤localMajor (localWeight (1/4) (1707947/200000) 1) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have u0' : |p 0 r (4*q 1 r)|≤(1782947/25000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs0_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 0 r (4*q 1 r)|≤localMajor (localWeight (1/4) (1707947/200000) 2) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have v0 : |rho 0 r|≤(9/100000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have e0 : |A 0 r-p0 r (q 1 r)|≤(134862111080009/100000000000000000000) := by
    have hh := first_mode_error he.2 u0' v0
    exact hh.trans (by norm_num)
  have hA0 : |A 0 r|≤(2007947134862111080009/100000000000000000000) := by
    rw [show A 0 r=(A 0 r-p0 r (q 1 r))+p0 r (q 1 r) by ring]
    linarith [abs_add_le (A 0 r-p0 r (q 1 r)) (p0 r (q 1 r))]
  have hB0 : |p0 r (q 1 r)|≤(2007947134862111080009/100000000000000000000) := u0.trans (by norm_num)
  have u1 : |p1 r (q 1 r)|≤(213652160241/1000000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs1_eval] at hh
    apply (by simpa using hh : |p1 r (q 1 r)|≤localMajor (localWeight (1/4) (1707947/200000) 1) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have u1' : |p 1 r (4*q 1 r)|≤(324201051731/125000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs1_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 1 r (4*q 1 r)|≤localMajor (localWeight (1/4) (1707947/200000) 2) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have v1 : |rho 1 r|≤(11/1562500000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have e1 : |A 1 r-p1 r (q 1 r)|≤(613064188823409/12500000000000000000) := by
    have hh := first_mode_error he.2 u1' v1
    exact hh.trans (by norm_num)
  have hA1 : |A 1 r|≤(2670652616076688823409/12500000000000000000) := by
    rw [show A 1 r=(A 1 r-p1 r (q 1 r))+p1 r (q 1 r) by ring]
    linarith [abs_add_le (A 1 r-p1 r (q 1 r)) (p1 r (q 1 r))]
  have hB1 : |p1 r (q 1 r)|≤(2670652616076688823409/12500000000000000000) := u1.trans (by norm_num)
  have u2 : |p2 r (q 1 r)|≤(2661006499153/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs2_eval] at hh
    apply (by simpa using hh : |p2 r (q 1 r)|≤localMajor (localWeight (1/4) (1707947/200000) 1) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have u2' : |p 2 r (4*q 1 r)|≤(99354057900953/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs2_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 2 r (4*q 1 r)|≤localMajor (localWeight (1/4) (1707947/200000) 2) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have v2 : |rho 2 r|≤(14279/25000000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have e2 : |A 2 r-p2 r (q 1 r)|≤(187878523490759239/100000000000000000000) := by
    have hh := first_mode_error he.2 u2' v2
    exact hh.trans (by norm_num)
  have hA2 : |A 2 r|≤(266100837793823490759239/100000000000000000000) := by
    rw [show A 2 r=(A 2 r-p2 r (q 1 r))+p2 r (q 1 r) by ring]
    linarith [abs_add_le (A 2 r-p2 r (q 1 r)) (p2 r (q 1 r))]
  have hB2 : |p2 r (q 1 r)|≤(266100837793823490759239/100000000000000000000) := u2.trans (by norm_num)
  have h01 := abs_le.mp (pair_error (A 0 r) (A 2 r) (p0 r (q 1 r)) (p2 r (q 1 r)) _ _ _ _ hA0 hA2 hB0 hB2 e0 e2)
  have h11 := abs_le.mp (pair_error (A 1 r) (A 1 r) (p1 r (q 1 r)) (p1 r (q 1 r)) _ _ _ _ hA1 hA1 hB1 hB1 e1 e1)
  nlinarith only [h01.2,h11.1,hpos]

end
end ThetaConcavity.Transition
