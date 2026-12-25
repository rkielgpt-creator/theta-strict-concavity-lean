module
public import TuranCompact
@[expose] public section
namespace ThetaConcavity
open Real ThetaLevelNine.Analysis ThetaConcavity.Ray
noncomputable section

private theorem enlarged_bound (a b u v s e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (he : e ≤ 1) (hb : |b| ≤ u*s) (hab : |a-b| ≤ v*s*e) :
    |a| ≤ (u+v)*s := by
  calc
    _ = |(a-b)+b| := by ring_nf
    _ ≤ |a-b|+|b| := abs_add_le ..
    _ ≤ v*s*e+u*s := add_le_add hab hb
    _ ≤ v*s*1+u*s := add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hv hs)) le_rfl
    _ = _ := by ring

theorem turan_normalized_sign {t : ℝ} (ht : 0<t)
    (h : 0<(A 1 (sqrt t))^2-A 0 (sqrt t)*A 2 (sqrt t)) : 0<turan S t := by
  unfold turan S
  rw [sqrt_frame_formula phi phi_contDiff 1 ht,sqrt_frame_formula phi phi_contDiff 2 ht]
  unfold frameScaled
  simp only [pow_one]
  change 0<(frame phi 1 (sqrt t)/(2*t))^2-frame phi 0 (sqrt t)*(frame phi 2 (sqrt t)/(2*t)^2)
  rw [frame_normalized_0,frame_normalized_1,frame_normalized_2]
  have he : (normalization (sqrt t)*A 1 (sqrt t)/(2*t))^2-
      normalization (sqrt t)*A 0 (sqrt t)*(normalization (sqrt t)*A 2 (sqrt t)/(2*t)^2) =
      (normalization (sqrt t))^2*((A 1 (sqrt t))^2-A 0 (sqrt t)*A 2 (sqrt t))/(2*t)^2 := by
    ring
  rw [he]
  exact div_pos (mul_pos (pow_pos (normalization_pos _) _) h) (by positivity)

theorem turan_ray_first {r Q : ℝ} (hr : 1/4≤r) (hq : 17/2≤Q) :
    1≤(p1 r Q)^2-p0 r Q*p2 r Q := by
  have hp : (p1 r Q)^2-p0 r Q*p2 r Q =
    r*((4*r-1)*(16*Q^2*(Q-3)+60*Q)+36*Q^2-60*Q+45) := by
    unfold p0 p1 p2
    ring
  rw [hp]
  have h1 : 0≤(4*r-1)*(16*Q^2*(Q-3)+60*Q) := by
    have : 0≤4*r-1 := by linarith
    have : 0≤Q-3 := by linarith
    have : 0≤Q := by linarith
    positivity
  have h2 : 4≤36*Q^2-60*Q+45 := by nlinarith [sq_nonneg (Q-2)]
  have hh : 4≤(4*r-1)*(16*Q^2*(Q-3)+60*Q)+36*Q^2-60*Q+45 := by linarith
  calc
    _ = (1/4:ℝ)*4 := by norm_num
    _ ≤ _ := mul_le_mul hr hh (by norm_num) (by linarith)

theorem turan_ray_normalized {r : ℝ} (hr : 1/4≤r) :
    0<(A 1 r)^2-A 0 r*A 2 r := by
  let Q := q 1 r
  let z := Q/(17/2)
  let w := exp (-3*(Q-17/2))
  have hQ := q_bounds hr
  have hq : 17/2≤Q := by simpa [Q,q] using hQ.1
  have hz : 0<z := by dsimp [z];positivity
  have hz1 : 1≤z := by dsimp [z];linarith
  have hw : 0≤w := by dsimp [w];positivity
  have hw1 : w≤1 := by dsimp [w];rw [← exp_zero];exact exp_le_exp.mpr (by linarith)
  have hzw : z^6*w≤1 := by
    have hh : z^6≤z^15 := pow_le_pow_right₀ hz1 (by decide)
    exact (mul_le_mul_of_nonneg_right hh hw).trans (ray_scaled_decay hq)
  let u0 : ℝ := 20
  let v0 : ℝ := 1/240000000
  let u1 : ℝ := 212
  let v1 : ℝ := 1/6500000
  let u2 : ℝ := 10527/4
  let v2 : ℝ := 1/175000
  let V0 := u0+v0
  let V1 := u1+v1
  let V2 := u2+v2
  have hp0 : |p0 r Q|≤u0*z^1 := (ray_mode0_bounds hr).1
  have hp1 : |p1 r Q|≤u1*z^3 := (ray_mode1_bounds hr).1
  have hp2 : |p2 r Q|≤u2*z^5 := (ray_mode2_bounds hr).1
  have ht0 : |A 0 r-p0 r Q|≤v0*z^1*w := (ray_mode0_bounds hr).2
  have ht1 : |A 1 r-p1 r Q|≤v1*z^3*w := (ray_mode1_bounds hr).2
  have ht2 : |A 2 r-p2 r Q|≤v2*z^5*w := (ray_mode2_bounds hr).2
  have ha0 : |A 0 r|≤V0*z^1 := enlarged_bound _ _ _ _ _ _ (by norm_num [u0]) (by norm_num [v0]) (by positivity) hw1 hp0 ht0
  have ha1 : |A 1 r|≤V1*z^3 := enlarged_bound _ _ _ _ _ _ (by norm_num [u1]) (by norm_num [v1]) (by positivity) hw1 hp1 ht1
  have ha2 : |A 2 r|≤V2*z^5 := enlarged_bound _ _ _ _ _ _ (by norm_num [u2]) (by norm_num [v2]) (by positivity) hw1 hp2 ht2
  have hb0 : |p0 r Q|≤V0*z^1 := hp0.trans (mul_le_mul_of_nonneg_right (by dsimp [V0,v0];linarith) (by positivity))
  have hb1 : |p1 r Q|≤V1*z^3 := hp1.trans (mul_le_mul_of_nonneg_right (by dsimp [V1,v1];linarith) (by positivity))
  have hb2 : |p2 r Q|≤V2*z^5 := hp2.trans (mul_le_mul_of_nonneg_right (by dsimp [V2,v2];linarith) (by positivity))
  have h02 := pair_error (A 0 r) (A 2 r) (p0 r Q) (p2 r Q) _ _ _ _ ha0 ha2 hb0 hb2 ht0 ht2
  have h11 := pair_error (A 1 r) (A 1 r) (p1 r Q) (p1 r Q) _ _ _ _ ha1 ha1 hb1 hb1 ht1 ht1
  have h02' : |A 0 r*A 2 r-p0 r Q*p2 r Q|≤v0*V2+V0*v2 := by
    calc
      _ ≤ _ := h02
      _ = (v0*V2+V0*v2)*(z^6*w) := by ring
      _ ≤ _ := by dsimp [V0,V2,u0,u2,v0,v2]; exact mul_le_of_le_one_right (by positivity) hzw
  have h11' : |A 1 r*A 1 r-p1 r Q*p1 r Q|≤v1*V1+V1*v1 := by
    calc
      _ ≤ _ := h11
      _ = (v1*V1+V1*v1)*(z^6*w) := by ring
      _ ≤ _ := by dsimp [V1,u1,v1]; exact mul_le_of_le_one_right (by positivity) hzw
  have hi := turan_ray_first hr hq
  have hsum : v0*V2+V0*v2+(v1*V1+V1*v1)<1 := by norm_num [v0,V0,u0,v1,V1,u1,v2,V2,u2]
  nlinarith only [(abs_le.mp h02').2,(abs_le.mp h11').1,hi,hsum]

theorem turan_ray_positive {t : ℝ} (ht : 1/16≤t) : 0<turan S t := by
  have ht0 : 0<t := by linarith
  apply turan_normalized_sign ht0
  apply turan_ray_normalized
  exact (Real.le_sqrt (by norm_num) ht0.le).2 (by nlinarith)

end
end ThetaConcavity
