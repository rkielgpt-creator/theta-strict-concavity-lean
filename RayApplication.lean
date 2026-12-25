module

public import ConcavitySolution
public import RayCertificate
public import IntervalCertificate

@[expose] public section
namespace ThetaConcavity
open Real ThetaConcavity.Ray
noncomputable section

def coeffs0 : List Coeff := [(-3,0,0), (2,0,1)]
theorem coeffs0_eval (r q : ℝ) : polyEval coeffs0 r q = p0 r q := by
  norm_num [polyEval,coeffEval,coeffs0,p0] <;> ring
theorem coeffs0_degree : ∀ a ∈ coeffs0, a.2.1+a.2.2 ≤ 1 := by
  intro a ha
  simp [coeffs0] at ha
  rcases ha with rfl | rfl
  all_goals decide
theorem coeffs0_qdegree : ∀ a ∈ coeffs0, a.2.2 ≤ 5 := by
  intro a ha
  simp [coeffs0] at ha
  rcases ha with rfl | rfl
  all_goals decide
theorem coeffs0_first : polyMajor coeffs0 1 = (20:ℝ) := by
  norm_num [polyMajor,coeffs0,coeffBound]
theorem coeffs0_tail : tailConst coeffs0 ≤ (1/240000000:ℝ) := by
  norm_num [tailConst,coeffs0,coeffBound,geoRatio]

def coeffs1 : List Coeff := [(-15,1,0), (30,1,1), (-8,1,2)]
theorem coeffs1_eval (r q : ℝ) : polyEval coeffs1 r q = p1 r q := by
  norm_num [polyEval,coeffEval,coeffs1,p1] <;> ring
theorem coeffs1_degree : ∀ a ∈ coeffs1, a.2.1+a.2.2 ≤ 3 := by
  intro a ha
  simp [coeffs1] at ha
  rcases ha with rfl | rfl | rfl
  all_goals decide
theorem coeffs1_qdegree : ∀ a ∈ coeffs1, a.2.2 ≤ 5 := by
  intro a ha
  simp [coeffs1] at ha
  rcases ha with rfl | rfl | rfl
  all_goals decide
theorem coeffs1_first : polyMajor coeffs1 1 = (212:ℝ) := by
  norm_num [polyMajor,coeffs1,coeffBound]
theorem coeffs1_tail : tailConst coeffs1 ≤ (1/6500000:ℝ) := by
  norm_num [tailConst,coeffs1,coeffBound,geoRatio]

def coeffs2 : List Coeff := [(15,1,0), (-30,1,1), (8,1,2), (-75,2,0), (330,2,1), (-224,2,2), (32,2,3)]
theorem coeffs2_eval (r q : ℝ) : polyEval coeffs2 r q = p2 r q := by
  norm_num [polyEval,coeffEval,coeffs2,p2] <;> ring
theorem coeffs2_degree : ∀ a ∈ coeffs2, a.2.1+a.2.2 ≤ 5 := by
  intro a ha
  simp [coeffs2] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
theorem coeffs2_qdegree : ∀ a ∈ coeffs2, a.2.2 ≤ 5 := by
  intro a ha
  simp [coeffs2] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
theorem coeffs2_first : polyMajor coeffs2 1 = (10527/4:ℝ) := by
  norm_num [polyMajor,coeffs2,coeffBound]
theorem coeffs2_tail : tailConst coeffs2 ≤ (1/175000:ℝ) := by
  norm_num [tailConst,coeffs2,coeffBound,geoRatio]

def coeffs3 : List Coeff := [(-45,1,0), (90,1,1), (-24,1,2), (225,2,0), (-990,2,1), (672,2,2), (-96,2,3), (-375,3,0), (3270,3,1), (-4232,3,2), (1440,3,3), (-128,3,4)]
theorem coeffs3_eval (r q : ℝ) : polyEval coeffs3 r q = p3 r q := by
  norm_num [polyEval,coeffEval,coeffs3,p3] <;> ring
theorem coeffs3_degree : ∀ a ∈ coeffs3, a.2.1+a.2.2 ≤ 7 := by
  intro a ha
  simp [coeffs3] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
theorem coeffs3_qdegree : ∀ a ∈ coeffs3, a.2.2 ≤ 5 := by
  intro a ha
  simp [coeffs3] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
theorem coeffs3_first : polyMajor coeffs3 1 = (298967/8:ℝ) := by
  norm_num [polyMajor,coeffs3,coeffBound]
theorem coeffs3_tail : tailConst coeffs3 ≤ (1/4370:ℝ) := by
  norm_num [tailConst,coeffs3,coeffBound,geoRatio]

def coeffs4 : List Coeff := [(225,1,0), (-450,1,1), (120,1,2), (-1125,2,0), (4950,2,1), (-3360,2,2), (480,2,3), (2250,3,0), (-19620,3,1), (25392,3,2), (-8640,3,3), (768,3,4), (-1875,4,0), (30930,4,1), (-68096,4,2), (41408,4,3), (-8448,4,4), (512,4,5)]
theorem coeffs4_eval (r q : ℝ) : polyEval coeffs4 r q = p4 r q := by
  norm_num [polyEval,coeffEval,coeffs4,p4] <;> ring
theorem coeffs4_degree : ∀ a ∈ coeffs4, a.2.1+a.2.2 ≤ 9 := by
  intro a ha
  simp [coeffs4] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
theorem coeffs4_qdegree : ∀ a ∈ coeffs4, a.2.2 ≤ 5 := by
  intro a ha
  simp [coeffs4] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide
theorem coeffs4_first : polyMajor coeffs4 1 = (38202921/64:ℝ) := by
  norm_num [polyMajor,coeffs4,coeffBound]
theorem coeffs4_tail : tailConst coeffs4 ≤ (1/104:ℝ) := by
  norm_num [tailConst,coeffs4,coeffBound,geoRatio]

open ThetaLevelNine.Analysis in
theorem normalized_tail_bound_of_coeffs (L : List Coeff) (j D : ℕ) {r : ℝ}
    (hr : 1/4 ≤ r) (heval : ∀ x y, polyEval L x y = p j x y)
    (hdeg : ∀ a ∈ L, a.2.1+a.2.2 ≤ D) (hj : ∀ a ∈ L, a.2.2 ≤ 5) :
    |A j r-p j r (q 1 r)| ≤ tailConst L * (q 1 r/(17/2))^D *
      exp (-3*(q 1 r-17/2)) := by
  let Q := q 1 r
  let z := Q/(17/2)
  let w := exp (-3*(Q-17/2))
  have hQ := q_bounds hr
  have hq : 17/2 ≤ Q := by simpa [Q,q] using hQ.1
  have hrq : 34*r ≤ Q := by simpa [Q,q] using hQ.2
  have hzw : 0 ≤ z^D*w := by
    have hz : 0 ≤ z := by dsimp [z]; positivity
    positivity
  have hb (n : ℕ) : |normalizedMode j r (n+1)| ≤ tailMajor L n * (z^D*w) := by
    have hh := polynomial_tail_term_bound L D n (by linarith : 0 ≤ r) hq hrq hdeg
    rw [heval] at hh
    unfold normalizedMode
    rw [show n+1+1=n+2 by omega, neg_mul]
    change |((n+2:ℕ):ℝ)^2 * exp (-((((n+2:ℕ):ℝ)^2-1)*Q)) *
      p j r (((n+2:ℕ):ℝ)^2*Q)| ≤ _
    dsimp [z,w]
    rw [← mul_assoc]
    exact hh
  have hs := (tailMajor_summable L hj).mul_right (z^D*w)
  have ha : Summable (fun n : ℕ => |normalizedMode j r (n+1)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hs
  rw [normalized_first_mode]
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑' n : ℕ, |normalizedMode j r (n+1)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun n : ℕ => normalizedMode j r (n+1))
          (by simpa only [Real.norm_eq_abs] using ha))
    _ ≤ ∑' n : ℕ, tailMajor L n * (z^D*w) := ha.tsum_le_tsum hb hs
    _ = (∑' n : ℕ, tailMajor L n) * (z^D*w) := tsum_mul_right
    _ ≤ tailConst L * (z^D*w) :=
      mul_le_mul_of_nonneg_right (tailMajor_tsum_bound L hj) hzw
    _ = _ := by dsimp [z,w,Q]; ring

open ThetaLevelNine.Analysis in
theorem ray_mode0_bounds {r : ℝ} (hr : 1/4 ≤ r) :
    |p0 r (q 1 r)| ≤ (20:ℝ)*(q 1 r/(17/2))^1 ∧
    |A 0 r-p0 r (q 1 r)| ≤ (1/240000000:ℝ)*(q 1 r/(17/2))^1*exp (-3*(q 1 r-17/2)) := by
  have hQ := q_bounds hr
  have hq : 17/2 ≤ q 1 r := by simpa [q] using hQ.1
  have hrq : 34*r ≤ q 1 r := by simpa [q] using hQ.2
  constructor
  · have hh := poly_bound coeffs0 1 (by linarith : 0 ≤ r) hq hrq (by norm_num : 0 ≤ (1:ℝ)) coeffs0_degree
    simpa [coeffs0_eval,coeffs0_first] using hh
  · have hh := normalized_tail_bound_of_coeffs coeffs0 0 1 hr (fun x y => coeffs0_eval x y) coeffs0_degree coeffs0_qdegree
    apply le_trans hh
    gcongr
    exact coeffs0_tail

open ThetaLevelNine.Analysis in
theorem ray_mode1_bounds {r : ℝ} (hr : 1/4 ≤ r) :
    |p1 r (q 1 r)| ≤ (212:ℝ)*(q 1 r/(17/2))^3 ∧
    |A 1 r-p1 r (q 1 r)| ≤ (1/6500000:ℝ)*(q 1 r/(17/2))^3*exp (-3*(q 1 r-17/2)) := by
  have hQ := q_bounds hr
  have hq : 17/2 ≤ q 1 r := by simpa [q] using hQ.1
  have hrq : 34*r ≤ q 1 r := by simpa [q] using hQ.2
  constructor
  · have hh := poly_bound coeffs1 3 (by linarith : 0 ≤ r) hq hrq (by norm_num : 0 ≤ (1:ℝ)) coeffs1_degree
    simpa [coeffs1_eval,coeffs1_first] using hh
  · have hh := normalized_tail_bound_of_coeffs coeffs1 1 3 hr (fun x y => coeffs1_eval x y) coeffs1_degree coeffs1_qdegree
    apply le_trans hh
    gcongr
    exact coeffs1_tail

open ThetaLevelNine.Analysis in
theorem ray_mode2_bounds {r : ℝ} (hr : 1/4 ≤ r) :
    |p2 r (q 1 r)| ≤ (10527/4:ℝ)*(q 1 r/(17/2))^5 ∧
    |A 2 r-p2 r (q 1 r)| ≤ (1/175000:ℝ)*(q 1 r/(17/2))^5*exp (-3*(q 1 r-17/2)) := by
  have hQ := q_bounds hr
  have hq : 17/2 ≤ q 1 r := by simpa [q] using hQ.1
  have hrq : 34*r ≤ q 1 r := by simpa [q] using hQ.2
  constructor
  · have hh := poly_bound coeffs2 5 (by linarith : 0 ≤ r) hq hrq (by norm_num : 0 ≤ (1:ℝ)) coeffs2_degree
    simpa [coeffs2_eval,coeffs2_first] using hh
  · have hh := normalized_tail_bound_of_coeffs coeffs2 2 5 hr (fun x y => coeffs2_eval x y) coeffs2_degree coeffs2_qdegree
    apply le_trans hh
    gcongr
    exact coeffs2_tail

open ThetaLevelNine.Analysis in
theorem ray_mode3_bounds {r : ℝ} (hr : 1/4 ≤ r) :
    |p3 r (q 1 r)| ≤ (298967/8:ℝ)*(q 1 r/(17/2))^7 ∧
    |A 3 r-p3 r (q 1 r)| ≤ (1/4370:ℝ)*(q 1 r/(17/2))^7*exp (-3*(q 1 r-17/2)) := by
  have hQ := q_bounds hr
  have hq : 17/2 ≤ q 1 r := by simpa [q] using hQ.1
  have hrq : 34*r ≤ q 1 r := by simpa [q] using hQ.2
  constructor
  · have hh := poly_bound coeffs3 7 (by linarith : 0 ≤ r) hq hrq (by norm_num : 0 ≤ (1:ℝ)) coeffs3_degree
    simpa [coeffs3_eval,coeffs3_first] using hh
  · have hh := normalized_tail_bound_of_coeffs coeffs3 3 7 hr (fun x y => coeffs3_eval x y) coeffs3_degree coeffs3_qdegree
    apply le_trans hh
    gcongr
    exact coeffs3_tail

open ThetaLevelNine.Analysis in
theorem ray_mode4_bounds {r : ℝ} (hr : 1/4 ≤ r) :
    |p4 r (q 1 r)| ≤ (38202921/64:ℝ)*(q 1 r/(17/2))^9 ∧
    |A 4 r-p4 r (q 1 r)| ≤ (1/104:ℝ)*(q 1 r/(17/2))^9*exp (-3*(q 1 r-17/2)) := by
  have hQ := q_bounds hr
  have hq : 17/2 ≤ q 1 r := by simpa [q] using hQ.1
  have hrq : 34*r ≤ q 1 r := by simpa [q] using hQ.2
  constructor
  · have hh := poly_bound coeffs4 9 (by linarith : 0 ≤ r) hq hrq (by norm_num : 0 ≤ (1:ℝ)) coeffs4_degree
    simpa [coeffs4_eval,coeffs4_first] using hh
  · have hh := normalized_tail_bound_of_coeffs coeffs4 4 9 hr (fun x y => coeffs4_eval x y) coeffs4_degree coeffs4_qdegree
    apply le_trans hh
    gcongr
    exact coeffs4_tail

private theorem enlarged_bound (a b u v s e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (he : e ≤ 1) (hb : |b| ≤ u*s) (hab : |a-b| ≤ v*s*e) :
    |a| ≤ (u+v)*s := by
  calc
    _ = |(a-b)+b| := by ring_nf
    _ ≤ |a-b|+|b| := abs_add_le ..
    _ ≤ v*s*e+u*s := add_le_add hab hb
    _ ≤ v*s*1+u*s := add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hv hs)) le_rfl
    _ = _ := by ring

open ThetaLevelNine.Analysis in
theorem ray_normalized_negative {r : ℝ} (hr : 1/4 ≤ r) :
    hankel3 (A 0 r) (A 1 r) (A 2 r) (A 3 r) (A 4 r) < 0 := by
  let Q := q 1 r
  let z := Q/(17/2)
  let w := exp (-3*(Q-17/2))
  have hQ := q_bounds hr
  have hq : 17/2 ≤ Q := by simpa [Q,q] using hQ.1
  have hz : 0 < z := by dsimp [z]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by
    dsimp [w]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hzw : z^15*w ≤ 1 := ray_scaled_decay hq
  let u0 : ℝ := 20
  let v0 : ℝ := 1/240000000
  let V0 := u0+v0
  have hp0 : |p0 r Q| ≤ u0*z^1 := (ray_mode0_bounds hr).1
  have ht0 : |A 0 r-p0 r Q| ≤ v0*z^1*w := (ray_mode0_bounds hr).2
  have ha0 : |A 0 r| ≤ V0*z^1 :=
    enlarged_bound _ _ _ _ _ _ (by norm_num [u0]) (by norm_num [v0]) (by positivity) hw1 hp0 ht0
  have hpV0 : |p0 r Q| ≤ V0*z^1 := hp0.trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [V0,v0]
    linarith)
  let u1 : ℝ := 212
  let v1 : ℝ := 1/6500000
  let V1 := u1+v1
  have hp1 : |p1 r Q| ≤ u1*z^3 := (ray_mode1_bounds hr).1
  have ht1 : |A 1 r-p1 r Q| ≤ v1*z^3*w := (ray_mode1_bounds hr).2
  have ha1 : |A 1 r| ≤ V1*z^3 :=
    enlarged_bound _ _ _ _ _ _ (by norm_num [u1]) (by norm_num [v1]) (by positivity) hw1 hp1 ht1
  have hpV1 : |p1 r Q| ≤ V1*z^3 := hp1.trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [V1,v1]
    linarith)
  let u2 : ℝ := 10527/4
  let v2 : ℝ := 1/175000
  let V2 := u2+v2
  have hp2 : |p2 r Q| ≤ u2*z^5 := (ray_mode2_bounds hr).1
  have ht2 : |A 2 r-p2 r Q| ≤ v2*z^5*w := (ray_mode2_bounds hr).2
  have ha2 : |A 2 r| ≤ V2*z^5 :=
    enlarged_bound _ _ _ _ _ _ (by norm_num [u2]) (by norm_num [v2]) (by positivity) hw1 hp2 ht2
  have hpV2 : |p2 r Q| ≤ V2*z^5 := hp2.trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [V2,v2]
    linarith)
  let u3 : ℝ := 298967/8
  let v3 : ℝ := 1/4370
  let V3 := u3+v3
  have hp3 : |p3 r Q| ≤ u3*z^7 := (ray_mode3_bounds hr).1
  have ht3 : |A 3 r-p3 r Q| ≤ v3*z^7*w := (ray_mode3_bounds hr).2
  have ha3 : |A 3 r| ≤ V3*z^7 :=
    enlarged_bound _ _ _ _ _ _ (by norm_num [u3]) (by norm_num [v3]) (by positivity) hw1 hp3 ht3
  have hpV3 : |p3 r Q| ≤ V3*z^7 := hp3.trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [V3,v3]
    linarith)
  let u4 : ℝ := 38202921/64
  let v4 : ℝ := 1/104
  let V4 := u4+v4
  have hp4 : |p4 r Q| ≤ u4*z^9 := (ray_mode4_bounds hr).1
  have ht4 : |A 4 r-p4 r Q| ≤ v4*z^9*w := (ray_mode4_bounds hr).2
  have ha4 : |A 4 r| ≤ V4*z^9 :=
    enlarged_bound _ _ _ _ _ _ (by norm_num [u4]) (by norm_num [v4]) (by positivity) hw1 hp4 ht4
  have hpV4 : |p4 r Q| ≤ V4*z^9 := hp4.trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [V4,v4]
    linarith)
  let E0 := v0*V2*V4+V0*v2*V4+V0*V2*v4
  have hE0 : 0 ≤ E0 := by dsimp [E0,V0,V2,V4,u0,u2,u4,v0,v2,v4]; positivity
  have htr0 := Interval.triple_error (A 0 r) (A 2 r) (A 4 r)
    (p0 r Q) (p2 r Q) (p4 r Q) (V0*z^1) (V2*z^5) (V4*z^9)
    (v0*z^1*w) (v2*z^5*w) (v4*z^9*w)
    ha0 ha2 ha4 hpV0 hpV2 hpV4 ht0 ht2 ht4
  have hb0 : |A 0 r*A 2 r*A 4 r-p0 r Q*p2 r Q*p4 r Q| ≤ E0 := by
    calc
      _ ≤ _ := htr0
      _ = E0*(z^15*w) := by dsimp only [E0]; ring
      _ ≤ E0 := by simpa using mul_le_mul_of_nonneg_left hzw hE0
  let E1 := v1*V2*V3+V1*v2*V3+V1*V2*v3
  have hE1 : 0 ≤ E1 := by dsimp [E1,V1,V2,V3,u1,u2,u3,v1,v2,v3]; positivity
  have htr1 := Interval.triple_error (A 1 r) (A 2 r) (A 3 r)
    (p1 r Q) (p2 r Q) (p3 r Q) (V1*z^3) (V2*z^5) (V3*z^7)
    (v1*z^3*w) (v2*z^5*w) (v3*z^7*w)
    ha1 ha2 ha3 hpV1 hpV2 hpV3 ht1 ht2 ht3
  have hb1 : |A 1 r*A 2 r*A 3 r-p1 r Q*p2 r Q*p3 r Q| ≤ E1 := by
    calc
      _ ≤ _ := htr1
      _ = E1*(z^15*w) := by dsimp only [E1]; ring
      _ ≤ E1 := by simpa using mul_le_mul_of_nonneg_left hzw hE1
  let E2 := v0*V3*V3+V0*v3*V3+V0*V3*v3
  have hE2 : 0 ≤ E2 := by dsimp [E2,V0,V3,V3,u0,u3,u3,v0,v3,v3]; positivity
  have htr2 := Interval.triple_error (A 0 r) (A 3 r) (A 3 r)
    (p0 r Q) (p3 r Q) (p3 r Q) (V0*z^1) (V3*z^7) (V3*z^7)
    (v0*z^1*w) (v3*z^7*w) (v3*z^7*w)
    ha0 ha3 ha3 hpV0 hpV3 hpV3 ht0 ht3 ht3
  have hb2 : |A 0 r*A 3 r*A 3 r-p0 r Q*p3 r Q*p3 r Q| ≤ E2 := by
    calc
      _ ≤ _ := htr2
      _ = E2*(z^15*w) := by dsimp only [E2]; ring
      _ ≤ E2 := by simpa using mul_le_mul_of_nonneg_left hzw hE2
  let E3 := v1*V1*V4+V1*v1*V4+V1*V1*v4
  have hE3 : 0 ≤ E3 := by dsimp [E3,V1,V1,V4,u1,u1,u4,v1,v1,v4]; positivity
  have htr3 := Interval.triple_error (A 1 r) (A 1 r) (A 4 r)
    (p1 r Q) (p1 r Q) (p4 r Q) (V1*z^3) (V1*z^3) (V4*z^9)
    (v1*z^3*w) (v1*z^3*w) (v4*z^9*w)
    ha1 ha1 ha4 hpV1 hpV1 hpV4 ht1 ht1 ht4
  have hb3 : |A 1 r*A 1 r*A 4 r-p1 r Q*p1 r Q*p4 r Q| ≤ E3 := by
    calc
      _ ≤ _ := htr3
      _ = E3*(z^15*w) := by dsimp only [E3]; ring
      _ ≤ E3 := by simpa using mul_le_mul_of_nonneg_left hzw hE3
  let E4 := v2*V2*V2+V2*v2*V2+V2*V2*v2
  have hE4 : 0 ≤ E4 := by dsimp [E4,V2,V2,V2,u2,u2,u2,v2,v2,v2]; positivity
  have htr4 := Interval.triple_error (A 2 r) (A 2 r) (A 2 r)
    (p2 r Q) (p2 r Q) (p2 r Q) (V2*z^5) (V2*z^5) (V2*z^5)
    (v2*z^5*w) (v2*z^5*w) (v2*z^5*w)
    ha2 ha2 ha2 hpV2 hpV2 hpV2 ht2 ht2 ht2
  have hb4 : |A 2 r*A 2 r*A 2 r-p2 r Q*p2 r Q*p2 r Q| ≤ E4 := by
    calc
      _ ≤ _ := htr4
      _ = E4*(z^15*w) := by dsimp only [E4]; ring
      _ ≤ E4 := by simpa using mul_le_mul_of_nonneg_left hzw hE4
  have hray := ray_first_mode_bound r Q hr hq
  have htotal : E0+2*E1+E2+E3+E4 < 2000 := by
    norm_num [E0,E1,E2,E3,E4,V0,V1,V2,V3,V4,u0,u1,u2,u3,u4,v0,v1,v2,v3,v4]
  have hba := abs_le.mp hb0
  have hbb := abs_le.mp hb1
  have hbc := abs_le.mp hb2
  have hbd := abs_le.mp hb3
  have hbe := abs_le.mp hb4
  simp [first_mode,hankel3,Matrix.det_fin_three] at hray ⊢
  linarith only [hray,hba.1,hba.2,hbb.1,hbb.2,hbc.1,hbc.2,hbd.1,hbd.2,hbe.1,hbe.2,htotal]

open ThetaLevelNine.Analysis in
theorem ray_theta_negative {t : ℝ} (ht : 1/16 ≤ t) : D3 S t < 0 := by
  have ht0 : 0 < t := by linarith
  apply theta_normalized_sign ht0
  apply ray_normalized_negative
  exact (Real.le_sqrt (by norm_num) ht0.le).2 (by nlinarith)

end
end ThetaConcavity
