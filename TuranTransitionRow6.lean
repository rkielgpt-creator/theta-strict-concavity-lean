module

public import TuranTransitionBase
public import TuranRay

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

def turanShear6 : List RatCoeff := [
  ((2902863416694123910347/156250000000000000000),0,0),
  ((-8407892507485677/625000000000000),0,1),
  ((-20669653431/2500000000),0,2),
  ((-9831/10000),0,3),
  ((28107635236056945068641/39062500000000000000),1,0),
  ((7956429186638523/78125000000000),1,1),
  ((-598278231/625000000),1,2),
  ((52/25),1,3),
  ((233736917194323396008723/19531250000000000000),2,0),
  ((90856050944727723/19531250000000),2,1),
  ((274006926969/312500000),2,2),
  ((64/1),2,3),
  ((69191854652688727961397/610351562500000000),3,0),
  ((404343856349871123/9765625000000),3,1),
  ((1766026026/390625),3,2),
  ((1634014507848658798954723/2441406250000000000),4,0),
  ((1730187882103447923/9765625000000),4,1),
  ((132659232/15625),4,2),
  ((1540841786579283669589441/610351562500000000),5,0),
  ((2365940386648671/6103515625),5,1),
  ((1841716274919131479045947/305175781250000000),6,0),
  ((91658707473072/244140625),6,1),
  ((1617555577757727955519/190734863281250),7,0),
  ((21110023853281930904/3814697265625),8,0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turanShear6_eq (x z : ℝ) :
    (p1 ((113/800)+x) ((1381867/250000)*(1+4*x+8*x^2)+z))^2-
    p0 ((113/800)+x) ((1381867/250000)*(1+4*x+8*x^2)+z)*p2 ((113/800)+x) ((1381867/250000)*(1+4*x+8*x^2)+z)=polyEval turanShear6 x z := by
  norm_num [p0,p1,p2,polyEval,termEval,turanShear6] <;> ring
theorem turanShear6_numeric : (37078092567/2000000000)≤cornerLower turanShear6 (29/800) (14573/5000000) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turan_slice6_positive {r : ℝ} (hra : (113/800)≤r) (hrb : r≤(71/400)) : 0<(A 1 r)^2-A 0 r*A 2 r := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1/4 := by linarith
  obtain ⟨hq,hq1⟩ := transition_q_bounds hr hr1
  have exa := exp_scaling_bracket (x:=4*((113/800):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exb := exp_scaling_bracket (x:=4*((71/400):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exX := exp_scaling_bracket (x:=4*((29/800):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  simp only [Nat.cast_one] at exa exb
  have hqaL : ((1381867/250000):ℝ)≤π*exp (4*((113/800):ℝ)) := by
    calc
      _ ≤ (3.14159265358979323846:ℝ)*(expPartial ((4*((113/800):ℝ))/1) 25)^1 := by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]
      _ ≤ _ := mul_le_mul pi_bracket.1 exa.1 (by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]) Real.pi_pos.le
  have hqaU : π*exp (4*((113/800):ℝ))≤(552746822857371/100000000000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((113/800):ℝ))/1) 25+expError ((4*((113/800):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exa.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hqbU : π*exp (4*((71/400):ℝ))≤(1597493/250000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((71/400):ℝ))/1) 25+expError ((4*((71/400):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exb.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hEX : exp (4*((29/800):ℝ))≤(115603957026803/100000000000000) := exX.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial])
  have hZ : ((552746822857371/100000000000000):ℝ)*exp (4*((29/800):ℝ))-(1381867/250000)*(1+4*((29/800):ℝ)+8*((29/800):ℝ)^2)≤(14573/5000000) := by
    have hh := mul_le_mul_of_nonneg_left hEX (by norm_num : 0≤((552746822857371/100000000000000):ℝ))
    linarith
  let x := r-((113/800):ℝ)
  let z := q 1 r-((1381867/250000):ℝ)*(1+4*x+8*x^2)
  have hx : 0≤x := by dsimp [x];linarith
  have hxX : x≤(29/800) := by dsimp [x];linarith
  have hrx : ((113/800):ℝ)+x=r := by dsimp [x];ring
  have hzq : ((1381867/250000):ℝ)*(1+4*x+8*x^2)+z=q 1 r := by dsimp [z];ring
  have hzz := curve_envelope (ra:=((113/800):ℝ)) (by norm_num : 0≤((1381867/250000):ℝ)) (by norm_num : ((1381867/250000):ℝ)≤(552746822857371/100000000000000)) hqaL hqaU hx hxX hZ
  rw [hrx] at hzz
  have hzz' : 0≤z ∧ z≤(14573/5000000) := by simpa [z,q] using hzz
  have hQa : ((1381867/250000):ℝ)≤q 1 r := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact hqaL.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le)
  have hqb : q 1 r≤(1597493/250000) := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans hqbU
  have eeL := exp_scaling_bracket (x:=3*((1597493/250000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have eeU := exp_scaling_bracket (x:=3*((1381867/250000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have he := epsilon_interval hQa hqb (by norm_num : 0<((189/10000000000):ℝ)) (by norm_num : 0<((25143/100000000000):ℝ))
    (eeL.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 4/((25143/100000000000):ℝ)≤(expPartial ((3*((1381867/250000):ℝ))/32) 25)^32).trans eeU.1)
  have e8 := exp_scaling_bracket (x:=8*((1381867/250000):ℝ)) (m:=64) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have h8 := omitted_exp_bound hQa (by norm_num : 0<((62461036908317720977309027/1000000000000000000000000000000000000000000000):ℝ))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 1/((62461036908317720977309027/1000000000000000000000000000000000000000000000):ℝ)≤(expPartial ((8*((1381867/250000):ℝ))/64) 25)^64).trans e8.1)
  have hfirst := poly_corner_lower turanShear6 hx hzz'.1 (by push_cast; exact hxX : x≤(((29/800):ℚ):ℝ)) (by push_cast; exact hzz'.2 : z≤(((14573/5000000):ℚ):ℝ))
  rw [← turanShear6_eq,hrx,hzq] at hfirst
  have hnum := (Rat.cast_le (K:=ℝ)).2 turanShear6_numeric
  push_cast at hnum
  have hpos := hnum.trans hfirst
  have u0 : |p0 r (q 1 r)|≤(1972493/125000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs0_eval] at hh
    apply (by simpa using hh : |p0 r (q 1 r)|≤localMajor (localWeight (71/400) (1597493/250000) 1) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have u0' : |p 0 r (4*q 1 r)|≤(1691243/31250) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs0_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 0 r (4*q 1 r)|≤localMajor (localWeight (71/400) (1597493/250000) 2) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have v0 : |rho 0 r|≤(8821/100000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have e0 : |A 0 r-p0 r (q 1 r)|≤(1360733527976821/100000000000000000000) := by
    have hh := first_mode_error he.2 u0' v0
    exact hh.trans (by norm_num)
  have hA0 : |A 0 r|≤(1577995760733527976821/100000000000000000000) := by
    rw [show A 0 r=(A 0 r-p0 r (q 1 r))+p0 r (q 1 r) by ring]
    linarith [abs_add_le (A 0 r-p0 r (q 1 r)) (p0 r (q 1 r))]
  have hB0 : |p0 r (q 1 r)|≤(1577995760733527976821/100000000000000000000) := u0.trans (by norm_num)
  have u1 : |p1 r (q 1 r)|≤(94670174769/1000000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs1_eval] at hh
    apply (by simpa using hh : |p1 r (q 1 r)|≤localMajor (localWeight (71/400) (1597493/250000) 1) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have u1' : |p 1 r (4*q 1 r)|≤(533233042747/500000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs1_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 1 r (4*q 1 r)|≤localMajor (localWeight (71/400) (1597493/250000) 2) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have v1 : |rho 1 r|≤(349193/50000000000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have e1 : |A 1 r-p1 r (q 1 r)|≤(6703539197068507/25000000000000000000) := by
    have hh := first_mode_error he.2 u1' v1
    exact hh.trans (by norm_num)
  have hA1 : |A 1 r|≤(2366761072764197068507/25000000000000000000) := by
    rw [show A 1 r=(A 1 r-p1 r (q 1 r))+p1 r (q 1 r) by ring]
    linarith [abs_add_le (A 1 r-p1 r (q 1 r)) (p1 r (q 1 r))]
  have hB1 : |p1 r (q 1 r)|≤(2366761072764197068507/25000000000000000000) := u1.trans (by norm_num)
  have u2 : |p2 r (q 1 r)|≤(714689200271/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs2_eval] at hh
    apply (by simpa using hh : |p2 r (q 1 r)|≤localMajor (localWeight (71/400) (1597493/250000) 1) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have u2' : |p 2 r (4*q 1 r)|≤(22780635408923/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs2_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 2 r (4*q 1 r)|≤localMajor (localWeight (71/400) (1597493/250000) 2) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have v2 : |rho 2 r|≤(56676007/100000000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have e2 : |A 2 r-p2 r (q 1 r)|≤(143193379035806749/25000000000000000000) := by
    have hh := first_mode_error he.2 u2' v2
    exact hh.trans (by norm_num)
  have hA2 : |A 2 r|≤(17867373200154035806749/25000000000000000000) := by
    rw [show A 2 r=(A 2 r-p2 r (q 1 r))+p2 r (q 1 r) by ring]
    linarith [abs_add_le (A 2 r-p2 r (q 1 r)) (p2 r (q 1 r))]
  have hB2 : |p2 r (q 1 r)|≤(17867373200154035806749/25000000000000000000) := u2.trans (by norm_num)
  have h01 := abs_le.mp (pair_error (A 0 r) (A 2 r) (p0 r (q 1 r)) (p2 r (q 1 r)) _ _ _ _ hA0 hA2 hB0 hB2 e0 e2)
  have h11 := abs_le.mp (pair_error (A 1 r) (A 1 r) (p1 r (q 1 r)) (p1 r (q 1 r)) _ _ _ _ hA1 hA1 hB1 hB1 e1 e1)
  nlinarith only [h01.2,h11.1,hpos]

end
end ThetaConcavity.Transition
