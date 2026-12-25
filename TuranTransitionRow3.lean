module

public import TuranTransitionBase
public import TuranRay

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

def turanShear3 : List RatCoeff := [
  ((24594638615168062986063/5120000000000000000000),0,0),
  ((-336116092442272533/25600000000000000),0,1),
  ((-958161568899/128000000000),0,2),
  ((-630199/640000),0,3),
  ((290174840747474537919789/1280000000000000000000),1,0),
  ((-292508076423405333/3200000000000000),1,1),
  ((-1424389125699/32000000000),1,2),
  ((-99/50),1,3),
  ((2912916011812983361804167/640000000000000000000),2,0),
  ((1380283833155121867/800000000000000),2,1),
  ((8193123837501/16000000000),2,2),
  ((64/1),2,3),
  ((1020152432094024108502863/20000000000000000000),3,0),
  ((9285066835231836267/400000000000000),3,1),
  ((4384872801/1250000),3,2),
  ((27654140431337394594100167/80000000000000000000),4,0),
  ((46878478301503625067/400000000000000),4,1),
  ((23370408/3125),4,2),
  ((28888698672893836725692589/20000000000000000000),5,0),
  ((8821310850198567/31250000000),5,1),
  ((37297920868834021560795663/10000000000000000000),6,0),
  ((2844666510867/9765625),6,1),
  ((4340656400508396524763/781250000000000),7,0),
  ((923347458095808663/244140625000),8,0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turanShear3_eq (x z : ℝ) :
    (p1 ((701/6400)+x) ((973767/200000)*(1+4*x+8*x^2)+z))^2-
    p0 ((701/6400)+x) ((973767/200000)*(1+4*x+8*x^2)+z)*p2 ((701/6400)+x) ((973767/200000)*(1+4*x+8*x^2)+z)=polyEval turanShear3 x z := by
  norm_num [p0,p1,p2,polyEval,termEval,turanShear3] <;> ring
theorem turanShear3_numeric : (24017802231/5000000000)≤cornerLower turanShear3 (29/6400) (59/10000000) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem turan_slice3_positive {r : ℝ} (hra : (701/6400)≤r) (hrb : r≤(73/640)) : 0<(A 1 r)^2-A 0 r*A 2 r := by
  have hr : 0≤r := by linarith
  have hr1 : r≤1/4 := by linarith
  obtain ⟨hq,hq1⟩ := transition_q_bounds hr hr1
  have exa := exp_scaling_bracket (x:=4*((701/6400):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exb := exp_scaling_bracket (x:=4*((73/640):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have exX := exp_scaling_bracket (x:=4*((29/6400):ℝ)) (m:=1) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  simp only [Nat.cast_one] at exa exb
  have hqaL : ((973767/200000):ℝ)≤π*exp (4*((701/6400):ℝ)) := by
    calc
      _ ≤ (3.14159265358979323846:ℝ)*(expPartial ((4*((701/6400):ℝ))/1) 25)^1 := by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]
      _ ≤ _ := mul_le_mul pi_bracket.1 exa.1 (by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial]) Real.pi_pos.le
  have hqaU : π*exp (4*((701/6400):ℝ))≤(243441797978729/50000000000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((701/6400):ℝ))/1) 25+expError ((4*((701/6400):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exa.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hqbU : π*exp (4*((73/640):ℝ))≤(4957889/1000000) := by
    calc
      _ ≤ (3.14159265358979323847:ℝ)*(expPartial ((4*((73/640):ℝ))/1) 25+expError ((4*((73/640):ℝ))/1) 25)^1 := mul_le_mul pi_bracket.2 exb.2 (exp_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have hEX : exp (4*((29/6400):ℝ))≤(50914512735829/50000000000000) := exX.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial])
  have hZ : ((243441797978729/50000000000000):ℝ)*exp (4*((29/6400):ℝ))-(973767/200000)*(1+4*((29/6400):ℝ)+8*((29/6400):ℝ)^2)≤(59/10000000) := by
    have hh := mul_le_mul_of_nonneg_left hEX (by norm_num : 0≤((243441797978729/50000000000000):ℝ))
    linarith
  let x := r-((701/6400):ℝ)
  let z := q 1 r-((973767/200000):ℝ)*(1+4*x+8*x^2)
  have hx : 0≤x := by dsimp [x];linarith
  have hxX : x≤(29/6400) := by dsimp [x];linarith
  have hrx : ((701/6400):ℝ)+x=r := by dsimp [x];ring
  have hzq : ((973767/200000):ℝ)*(1+4*x+8*x^2)+z=q 1 r := by dsimp [z];ring
  have hzz := curve_envelope (ra:=((701/6400):ℝ)) (by norm_num : 0≤((973767/200000):ℝ)) (by norm_num : ((973767/200000):ℝ)≤(243441797978729/50000000000000)) hqaL hqaU hx hxX hZ
  rw [hrx] at hzz
  have hzz' : 0≤z ∧ z≤(59/10000000) := by simpa [z,q] using hzz
  have hQa : ((973767/200000):ℝ)≤q 1 r := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact hqaL.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le)
  have hqb : q 1 r≤(4957889/1000000) := by
    simp only [q,Nat.cast_one,one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le).trans hqbU
  have eeL := exp_scaling_bracket (x:=3*((4957889/1000000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have eeU := exp_scaling_bracket (x:=3*((973767/200000):ℝ)) (m:=32) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have he := epsilon_interval hQa hqb (by norm_num : 0<((69419/50000000000):ℝ)) (by norm_num : 0<((90679/50000000000):ℝ))
    (eeL.2.trans (by norm_num [expPartial,expError,Finset.sum_range_succ,Nat.factorial]))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 4/((90679/50000000000):ℝ)≤(expPartial ((3*((973767/200000):ℝ))/32) 25)^32).trans eeU.1)
  have e8 := exp_scaling_bracket (x:=8*((973767/200000):ℝ)) (m:=64) (n:=25) (by norm_num) (by decide) (by norm_num) (by decide)
  have h8 := omitted_exp_bound hQa (by norm_num : 0<((12132061680051420635559002307/1000000000000000000000000000000000000000000000):ℝ))
    ((by norm_num [expPartial,Finset.sum_range_succ,Nat.factorial] : 1/((12132061680051420635559002307/1000000000000000000000000000000000000000000000):ℝ)≤(expPartial ((8*((973767/200000):ℝ))/64) 25)^64).trans e8.1)
  have hfirst := poly_corner_lower turanShear3 hx hzz'.1 (by push_cast; exact hxX : x≤(((29/6400):ℚ):ℝ)) (by push_cast; exact hzz'.2 : z≤(((59/10000000):ℚ):ℝ))
  rw [← turanShear3_eq,hrx,hzq] at hfirst
  have hnum := (Rat.cast_le (K:=ℝ)).2 turanShear3_numeric
  push_cast at hnum
  have hpos := hnum.trans hfirst
  have u0 : |p0 r (q 1 r)|≤(6457889/500000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs0_eval] at hh
    apply (by simpa using hh : |p0 r (q 1 r)|≤localMajor (localWeight (73/640) (4957889/1000000) 1) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have u0' : |p 0 r (4*q 1 r)|≤(5332889/125000) := by
    have hh := local_poly_bound coeffs0 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs0_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 0 r (4*q 1 r)|≤localMajor (localWeight (73/640) (4957889/1000000) 2) coeffs0).trans
    norm_num [localMajor,localWeight,coeffs0]
  have v0 : |rho 0 r|≤(1713169/100000000000000000000) := by
    apply (rho_bound coeffs0 0 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs0_eval x y) coeffs0_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs0]
  have e0 : |A 0 r-p0 r (q 1 r)|≤(7737296667809169/100000000000000000000) := by
    have hh := first_mode_error he.2 u0' v0
    exact hh.trans (by norm_num)
  have hA0 : |A 0 r|≤(1291585537296667809169/100000000000000000000) := by
    rw [show A 0 r=(A 0 r-p0 r (q 1 r))+p0 r (q 1 r) by ring]
    linarith [abs_add_le (A 0 r-p0 r (q 1 r)) (p0 r (q 1 r))]
  have hB0 : |p0 r (q 1 r)|≤(1291585537296667809169/100000000000000000000) := u0.trans (by norm_num)
  have u1 : |p1 r (q 1 r)|≤(41106069217/1000000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs1_eval] at hh
    apply (by simpa using hh : |p1 r (q 1 r)|≤localMajor (localWeight (73/640) (4957889/1000000) 1) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have u1' : |p 1 r (4*q 1 r)|≤(214224863949/500000000) := by
    have hh := local_poly_bound coeffs1 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs1_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 1 r (4*q 1 r)|≤localMajor (localWeight (73/640) (4957889/1000000) 2) coeffs1).trans
    norm_num [localMajor,localWeight,coeffs1]
  have v1 : |rho 1 r|≤(135650187/100000000000000000000) := by
    apply (rho_bound coeffs1 1 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs1_eval x y) coeffs1_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs1]
  have e1 : |A 1 r-p1 r (q 1 r)|≤(77702785887775671/100000000000000000000) := by
    have hh := first_mode_error he.2 u1' v1
    exact hh.trans (by norm_num)
  have hA1 : |A 1 r|≤(4110684624485887775671/100000000000000000000) := by
    rw [show A 1 r=(A 1 r-p1 r (q 1 r))+p1 r (q 1 r) by ring]
    linarith [abs_add_le (A 1 r-p1 r (q 1 r)) (p1 r (q 1 r))]
  have hB1 : |p1 r (q 1 r)|≤(4110684624485887775671/100000000000000000000) := u1.trans (by norm_num)
  have u2 : |p2 r (q 1 r)|≤(185740468223/1000000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(1:ℝ))
    rw [coeffs2_eval] at hh
    apply (by simpa using hh : |p2 r (q 1 r)|≤localMajor (localWeight (73/640) (4957889/1000000) 1) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have u2' : |p 2 r (4*q 1 r)|≤(613489222791/125000000) := by
    have hh := local_poly_bound coeffs2 hr hrb (by linarith : 0≤q 1 r) hqb (by norm_num : 0≤(2:ℝ))
    rw [coeffs2_eval] at hh
    rw [show (2:ℝ)^2=4 by norm_num] at hh
    apply (by simpa [p] using hh : |p 2 r (4*q 1 r)|≤localMajor (localWeight (73/640) (4957889/1000000) 2) coeffs2).trans
    norm_num [localMajor,localWeight,coeffs2]
  have v2 : |rho 2 r|≤(5504205851/50000000000000000000) := by
    apply (rho_bound coeffs2 2 hr hr1 hq hq1 h8 (fun x y => by simpa [p] using coeffs2_eval x y) coeffs2_qdegree).trans
    norm_num [transTailConst,transWeight,transRatio,coeffs2]
  have e2 : |A 2 r-p2 r (q 1 r)|≤(445044719371926563/50000000000000000000) := by
    have hh := first_mode_error he.2 u2' v2
    exact hh.trans (by norm_num)
  have hA2 : |A 2 r|≤(9287468455869371926563/50000000000000000000) := by
    rw [show A 2 r=(A 2 r-p2 r (q 1 r))+p2 r (q 1 r) by ring]
    linarith [abs_add_le (A 2 r-p2 r (q 1 r)) (p2 r (q 1 r))]
  have hB2 : |p2 r (q 1 r)|≤(9287468455869371926563/50000000000000000000) := u2.trans (by norm_num)
  have h01 := abs_le.mp (pair_error (A 0 r) (A 2 r) (p0 r (q 1 r)) (p2 r (q 1 r)) _ _ _ _ hA0 hA2 hB0 hB2 e0 e2)
  have h11 := abs_le.mp (pair_error (A 1 r) (A 1 r) (p1 r (q 1 r)) (p1 r (q 1 r)) _ _ _ _ hA1 hA1 hB1 hB1 e1 e1)
  nlinarith only [h01.2,h11.1,hpos]

end
end ThetaConcavity.Transition
