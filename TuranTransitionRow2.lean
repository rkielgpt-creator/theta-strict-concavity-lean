module

public import TuranTransitionBase
public import TuranRay

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

def turanShear2 : List RatCoeff := [
  ((11040781653302842992567399/2560000000000000000000000),0,0),
  ((-33059444842092746373/2560000000000000000),0,1),
  ((-18898434963243/2560000000000),0,2),
  ((-2508471/2560000),0,3),
  ((132374204932668268703665397/640000000000000000000000),1,0),
  ((-31643691605877189573/320000000000000000),1,1),
  ((-29939940065643/640000000000),1,2),
  ((-227/100),1,3),
  ((1350296703701310086696765791/320000000000000000000000),2,0),
  ((126101690176026427227/80000000000000000),2,1),
  ((156635299671957/320000000000),2,2),
  ((64/1),2,3),
  ((479842083156036881512230999/10000000000000000000000),3,0),
  ((887946221917921720827/40000000000000000),3,1),
  ((43033381209/12500000),3,2),
  ((13162546596127719699646437791/40000000000000000000000),4,0),
  ((4547310281118154668027/40000000000000000),4,1),
  ((115797864/15625),4,2),
  ((13866259670922282511028410997/10000000000000000000000),5,0),
  ((431117989478538999/1562500000000),5,1),
  ((18012175761371871884927266599/5000000000000000000000),6,0),
  ((69839298473763/244140625),6,1),
  ((1052801602645194157500563/195312500000000000),7,0),
  ((112322799812780770031/30517578125000),8,0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turanShear2_eq (x z : ℝ) :
    (p1 ((1373/12800)+x) ((4824911/1000000)*(1+4*x+8*x^2)+z))^2-
    p0 ((1373/12800)+x) ((4824911/1000000)*(1+4*x+8*x^2)+z)*p2 ((1373/12800)+x) ((4824911/1000000)*(1+4*x+8*x^2)+z)=polyEval turanShear2 x z := by
  norm_num [p0,p1,p2,polyEval,termEval,turanShear2] <;> ring
theorem turanShear2_numeric : (10781957497/2500000000)≤cornerLower turanShear2 (29/12800) (17/10000000) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turan_slice2_positive {r : ℝ} (hra : (1373/12800)≤r) (hrb : r≤(701/6400)) : 0<(A 1 r)^2-A 0 r*A 2 r := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1/4 := by linarith
  obtain ⟨hq,hq1⟩ := transition_q_bounds hr hr1
  have exa := exp_scaling_bracket (x:=4*((1373/12800):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exb := exp_scaling_bracket (x:=4*((701/6400):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exX := exp_scaling_bracket (x:=4*((29/12800):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  simp only [Nat.cast_one] at exa exb
  have hqaL : ((4824911/1000000):ℝ)≤π*exp (4*((1373/12800):ℝ)) := by
    calc
      _ ≤ (3.14159265358979323846:ℝ)*(expPartial ((4*((1373/12800):ℝ))/1) 25)^1 := by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]
      _ ≤ _ := mul_le_mul pi_bracket.1 exa.1 (by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]) Real.pi_pos.le
  have hqaU : π*exp (4*((1373/12800):ℝ))≤(1884731041863/390625000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((1373/12800):ℝ))/1) 25+expError ((4*((1373/12800):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exa.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hqbU : π*exp (4*((701/6400):ℝ))≤(1217209/250000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((701/6400):ℝ))/1) 25+expError ((4*((701/6400):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exb.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hEX : exp (4*((29/12800):ℝ))≤(25227592219589/25000000000000) := exX.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial])
  have hZ : ((1884731041863/390625000000):ℝ)*exp (4*((29/12800):ℝ))-(4824911/1000000)*(1+4*((29/12800):ℝ)+8*((29/12800):ℝ)^2)≤(17/10000000) := by
    have hh := mul_le_mul_of_nonneg_left hEX (by norm_num : 0≤((1884731041863/390625000000):ℝ))
    linarith
  let x := r-((1373/12800):ℝ)
  let z := q 1 r-((4824911/1000000):ℝ)*(1+4*x+8*x^2)
  have hx : 0≤x := by dsimp [x];linarith
  have hxX : x≤(29/12800) := by dsimp [x];linarith
  have hrx : ((1373/12800):ℝ)+x=r := by dsimp [x];ring
  have hzq : ((4824911/1000000):ℝ)*(1+4*x+8*x^2)+z=q 1 r := by dsimp [z];ring
  have hzz := curve_envelope (ra:=((1373/12800):ℝ)) (by norm_num : 0≤((4824911/1000000):ℝ)) (by norm_num : ((4824911/1000000):ℝ)≤(1884731041863/390625000000)) hqaL hqaU hx hxX hZ
  rw [hrx] at hzz
  have hzz' : 0≤z ∧ z≤(17/10000000) := by simpa [z,q] using hzz
  have hQa : ((4824911/1000000):ℝ)≤q 1 r := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact hqaL.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le)
  have hqb : q 1 r≤(1217209/250000) := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans hqbU
  have eeL := exp_scaling_bracket (x:=3*((1217209/250000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have eeU := exp_scaling_bracket (x:=3*((4824911/1000000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have he := epsilon_interval hQa hqb (by norm_num : 0<((45339/25000000000):ℝ)) (by norm_num : 0<((103451/50000000000):ℝ))
    (eeL.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 4/((103451/50000000000):ℝ)≤(expPartial ((3*((4824911/1000000):ℝ))/32) 25)^32).trans eeU.1)
  have e8 := exp_scaling_bracket (x:=8*((4824911/1000000):ℝ)) (m:=64) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have h8 := omitted_exp_bound hQa (by norm_num : 0<((17240196686373387298923714017/1000000000000000000000000000000000000000000000):ℝ))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 1/((17240196686373387298923714017/1000000000000000000000000000000000000000000000):ℝ)≤(expPartial ((8*((4824911/1000000):ℝ))/64) 25)^64).trans e8.1)
  have hfirst := poly_corner_lower turanShear2 hx hzz'.1 (by push_cast; exact hxX : x≤(((29/12800):ℚ):ℝ)) (by push_cast; exact hzz'.2 : z≤(((17/10000000):ℚ):ℝ))
  rw [← turanShear2_eq,hrx,hzq] at hfirst
  have hnum := (Rat.cast_le (K:=ℝ)).2 turanShear2_numeric
  push_cast at hnum
  have hpos := hnum.trans hfirst
  have u0 : |p0 r (q 1 r)|≤(1592209/125000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs0_eval] at hh
    apply (by simpa using hh : |p0 r (q 1 r)|≤localMajor (localWeight (701/6400) (1217209/250000) 1) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have u0' : |p 0 r (4*q 1 r)|≤(1310959/31250) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs0_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 0 r (4*q 1 r)|≤localMajor (localWeight (701/6400) (1217209/250000) 2) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have v0 : |rho 0 r|≤(2434489/100000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have e0 : |A 0 r-p0 r (q 1 r)|≤(8679681251010489/100000000000000000000) := by
    have hh := first_mode_error he.2 u0' v0
    exact hh.trans (by norm_num)
  have hA0 : |A 0 r|≤(1273775879681251010489/100000000000000000000) := by
    rw [show A 0 r=(A 0 r-p0 r (q 1 r))+p0 r (q 1 r) by ring]
    linarith [abs_add_le (A 0 r-p0 r (q 1 r)) (p0 r (q 1 r))]
  have hB0 : |p0 r (q 1 r)|≤(1273775879681251010489/100000000000000000000) := u0.trans (by norm_num)
  have u1 : |p1 r (q 1 r)|≤(7682731999/200000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs1_eval] at hh
    apply (by simpa using hh : |p1 r (q 1 r)|≤localMajor (localWeight (701/6400) (1217209/250000) 1) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have u1' : |p 1 r (4*q 1 r)|≤(198994869567/500000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs1_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 1 r (4*q 1 r)|≤localMajor (localWeight (701/6400) (1217209/250000) 2) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have v1 : |rho 1 r|≤(4819123/2500000000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have e1 : |A 1 r-p1 r (q 1 r)|≤(20586218299766947/25000000000000000000) := by
    have hh := first_mode_error he.2 u1' v1
    exact hh.trans (by norm_num)
  have hA1 : |A 1 r|≤(960362086093299766947/25000000000000000000) := by
    rw [show A 1 r=(A 1 r-p1 r (q 1 r))+p1 r (q 1 r) by ring]
    linarith [abs_add_le (A 1 r-p1 r (q 1 r)) (p1 r (q 1 r))]
  have hB1 : |p1 r (q 1 r)|≤(960362086093299766947/25000000000000000000) := u1.trans (by norm_num)
  have u2 : |p2 r (q 1 r)|≤(6664178743/40000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs2_eval] at hh
    apply (by simpa using hh : |p2 r (q 1 r)|≤localMajor (localWeight (701/6400) (1217209/250000) 1) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have u2' : |p 2 r (4*q 1 r)|≤(4331113672729/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs2_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 2 r (4*q 1 r)|≤localMajor (localWeight (701/6400) (1217209/250000) 2) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have v2 : |rho 2 r|≤(1955430041/12500000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have e2 : |A 2 r-p2 r (q 1 r)|≤(448058048379207943/50000000000000000000) := by
    have hh := first_mode_error he.2 u2' v2
    exact hh.trans (by norm_num)
  have hA2 : |A 2 r|≤(8330671486798379207943/50000000000000000000) := by
    rw [show A 2 r=(A 2 r-p2 r (q 1 r))+p2 r (q 1 r) by ring]
    linarith [abs_add_le (A 2 r-p2 r (q 1 r)) (p2 r (q 1 r))]
  have hB2 : |p2 r (q 1 r)|≤(8330671486798379207943/50000000000000000000) := u2.trans (by norm_num)
  have h01 := abs_le.mp (pair_error (A 0 r) (A 2 r) (p0 r (q 1 r)) (p2 r (q 1 r)) _ _ _ _ hA0 hA2 hB0 hB2 e0 e2)
  have h11 := abs_le.mp (pair_error (A 1 r) (A 1 r) (p1 r (q 1 r)) (p1 r (q 1 r)) _ _ _ _ hA1 hA1 hB1 hB1 e1 e1)
  nlinarith only [h01.2,h11.1,hpos]

end
end ThetaConcavity.Transition
