module

public import ComplexTheta
public import CompactData
public import ConcavitySolution

@[expose] public section
namespace ThetaConcavity.Taylor
open Real Set Finset
open ThetaConcavity.ComplexAnalysis
noncomputable section

theorem scalar_deriv_series {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ENNReal}
    (h : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) :
    HasFPowerSeriesOnBall (deriv f)
      (FormalMultilinearSeries.ofScalars ℝ (fun n => (n+1:ℝ)*c (n+1))) 0 r := by
  have hh := (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).comp_hasFPowerSeriesOnBall h.fderiv
  convert! hh using 1
  ext n
  simp [FormalMultilinearSeries.ofScalars]

def dcoeff (j n : ℕ) : ℝ :=
    ((n+1).ascFactorial j:ℝ)*evenCoeff (n+j)

theorem dcoeff_zero (n : ℕ) : dcoeff 0 n = evenCoeff n := by
  simp [dcoeff]

theorem dcoeff_succ (j n : ℕ) : dcoeff (j+1) n = (n+1:ℝ)*dcoeff j (n+1) := by
  have hn : (n+1).ascFactorial (j+1) = (n+1)*(n+2).ascFactorial j := by
    have h := Nat.ascFactorial_mul_ascFactorial (n+1) 1 j
    rw [show 1+j=j+1 by omega, show n+1+1=n+2 by omega] at h
    simpa [Nat.ascFactorial_succ] using h.symm
  unfold dcoeff
  rw [hn]
  push_cast
  rw [show n+(j+1)=n+1+j by omega]
  ring

theorem dcoeff_factorial (j n : ℕ) :
    dcoeff j n = ((n+j).factorial:ℝ)/(n.factorial:ℝ)*evenCoeff (n+j) := by
  unfold dcoeff
  have hn : (n.factorial:ℝ)*((n+1).ascFactorial j:ℝ) = ((n+j).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_ascFactorial n j
  rw [← hn]
  field_simp

theorem derivative_analytic_ball (j : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv j analyticS)
      (FormalMultilinearSeries.ofScalars ℝ (dcoeff j)) 0 R2 := by
  induction j with
  | zero =>
    rw [show dcoeff 0 = evenCoeff from funext dcoeff_zero]
    simpa [evenP] using analyticS_analytic_ball
  | succ j ih =>
    rw [iteratedDeriv_succ]
    convert scalar_deriv_series ih using 2
    funext n
    exact dcoeff_succ j n

theorem derivative_expansion {t : ℝ} (ht : |t| < 1/9) (j : ℕ) :
    HasSum (fun n : ℕ => dcoeff j n*t^n) (iteratedDeriv j analyticS t) := by
  have hy : t ∈ Metric.eball (0:ℝ) R2 := by
    rw [mem_eball_zero_iff,enorm_lt_coe]
    exact_mod_cast ht
  have h := (derivative_analytic_ball j).hasSum hy
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using h

def endpointMajor (j n : ℕ) : ℝ :=
  1000000*(9:ℝ)^j*((n+1).ascFactorial j:ℝ)*((3969/40000:ℝ)^n)

theorem endpointMajor_nonneg (j n : ℕ) : 0 ≤ endpointMajor j n := by
  unfold endpointMajor
  positivity

theorem derivative_term_bound (j n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 441/40000) :
    |dcoeff j n*t^n| ≤ endpointMajor j n := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht _),dcoeff,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((n+1).ascFactorial j:ℝ))]
  calc
    _ ≤ ((n+1).ascFactorial j:ℝ)*(1000000*(9:ℝ)^(n+j))*(441/40000:ℝ)^n := by
      gcongr
      exact evenCoeff_bound (n+j)
    _ = _ := by unfold endpointMajor; rw [pow_add,show (3969/40000:ℝ)=9*(441/40000) by norm_num,mul_pow]; ring

theorem endpointMajor_ratio {j n : ℕ} (hj : j≤4) (hn : 19≤n) :
    endpointMajor j (n+1) ≤ endpointMajor j n/8 := by
  have hmul : ((n+1:ℕ):ℝ) * ((n+2).ascFactorial j:ℝ) =
      ((n+1+j:ℕ):ℝ)*((n+1).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.succ_ascFactorial (n+1) j
  have hn' : (20:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 20≤n+1 by omega)
  have hj' : (j:ℝ) ≤ 4 := by exact_mod_cast hj
  have hratio : ((n+1+j:ℕ):ℝ) ≤ (6/5:ℝ)*((n+1:ℕ):ℝ) := by
    push_cast at *
    linarith
  have hfac : ((n+2).ascFactorial j:ℝ) ≤ (6/5:ℝ)*((n+1).ascFactorial j:ℝ) := by
    have h : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_left _ h
    rw [hmul]
    calc
      _ ≤ ((6/5:ℝ)*((n+1:ℕ):ℝ))*((n+1).ascFactorial j:ℝ) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  unfold endpointMajor
  rw [pow_succ]
  calc
    _ ≤ 1000000*(9:ℝ)^j*((6/5:ℝ)*((n+1).ascFactorial j:ℝ))*
      ((3969/40000:ℝ)^n*(3969/40000:ℝ)) := by gcongr
    _ = ((6/5:ℝ)*(3969/40000))*(1000000*(9:ℝ)^j*((n+1).ascFactorial j:ℝ)*(3969/40000:ℝ)^n) := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show (6/5:ℝ)*(3969/40000)≤1/8 by norm_num)
        (show 0 ≤ 1000000*(9:ℝ)^j*((n+1).ascFactorial j:ℝ)*(3969/40000:ℝ)^n by positivity)
      convert hh using 1 <;> ring

theorem endpointMajor_tail {j : ℕ} (hj : j≤4) (n : ℕ) :
    endpointMajor j (n+19) ≤ endpointMajor j 19*(1/8:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = endpointMajor j ((n+19)+1) := by congr 1
      _ ≤ endpointMajor j (n+19)/8 := endpointMajor_ratio hj (by omega)
      _ ≤ (endpointMajor j 19*(1/8:ℝ)^n)/8 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem compact_remainder {j : ℕ} (hj : j≤4) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 441/40000) :
    |iteratedDeriv j analyticS t - ∑ n ∈ range 19, dcoeff j n*t^n| ≤
      (8/7:ℝ)*endpointMajor j 19 := by
  have ht' : |t| < 1/9 := by rw [abs_of_nonneg ht]; linarith
  have hs := derivative_expansion ht' j
  rw [← hs.tsum_eq,← hs.summable.sum_add_tsum_nat_add 19,add_sub_cancel_left]
  have hb (n : ℕ) : |dcoeff j (n+19)*t^(n+19)| ≤ endpointMajor j 19*(1/8:ℝ)^n :=
    (derivative_term_bound j (n+19) ht ht1).trans (endpointMajor_tail hj n)
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num)).mul_left (endpointMajor j 19)
  have ha : Summable (fun n : ℕ => |dcoeff j (n+19)*t^(n+19)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hg
  calc
    _ ≤ ∑' n : ℕ, |dcoeff j (n+19)*t^(n+19)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun n : ℕ => dcoeff j (n+19)*t^(n+19))
        (by simpa only [Real.norm_eq_abs] using ha)
    _ ≤ ∑' n : ℕ, endpointMajor j 19*(1/8:ℝ)^n := ha.tsum_le_tsum hb hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

open ThetaConcavity.Compact ThetaConcavity.Interval in
def approximant (j : ℕ) (x : ℝ) : ℝ := evalList x (coeffList j)/(scale:ℝ)

open ThetaConcavity.Compact ThetaConcavity.Interval in
theorem approx_abs (j : Fin 5) {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    |approximant j x| ≤ (sizes[j.val]?.getD 0:ℝ) := by
  have h := eval_scaled_sum x (coeffList j) (scale:ℚ)
  rw [coeff_length j] at h
  push_cast at h
  change approximant j x = _ at h
  rw [h,← bernstein_expansion]
  calc
    _ ≤ ∑ k ∈ range 19, |bernsteinCoeff 18 (fun j' => (rationalCoeff (coeffList j) (scale:ℚ) j':ℝ)) k *
        bernsteinWeight 18 k x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range 19, (sizes[j.val]?.getD 0:ℝ)*bernsteinWeight 18 k x := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul,abs_of_nonneg (bernsteinWeight_nonneg 18 k hx hx1)]
      apply mul_le_mul_of_nonneg_right _ (bernsteinWeight_nonneg 18 k hx hx1)
      rw [← rationalBernstein_cast]
      exact_mod_cast derivative_bernstein_bound j ⟨k,mem_range.mp hk⟩
    _ = _ := by rw [← mul_sum,bernstein_partition,mul_one]

open ThetaConcavity.Compact in
theorem approx_det_upper {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    hankel3 (approximant 0 x) (approximant 1 x) (approximant 2 x)
      (approximant 3 x) (approximant 4 x) ≤ -212578 := by
  have h := compact_poly_upper x hx hx1
  have he : hankel3 (approximant 0 x) (approximant 1 x) (approximant 2 x)
      (approximant 3 x) (approximant 4 x) = evalList x detCoeffs/(scale:ℝ)^3 := by
    simp [hankel3,Matrix.det_fin_three,approximant,coeffList,eval_compact_det]
    ring
  rw [he]
  exact h

open ThetaConcavity.Compact in
def coeffAccuracy : Prop := ∀ j : Fin 5, ∀ n : Fin 19,
  |dcoeff j n*(441/40000:ℝ)^n.val - (rationalCoeff (coeffList j) (scale:ℚ) n:ℝ)| ≤ 1/100000000

open ThetaConcavity.Compact in
theorem finite_approx_error (j : Fin 5) (hc : coeffAccuracy) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤441/40000) :
    |(∑ n ∈ range 19, dcoeff j n*t^n) - approximant j (t/(441/40000))| ≤ 19/100000000 := by
  let x := t/(441/40000)
  have hx : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := by dsimp [x]; linarith
  have h := eval_scaled_sum x (coeffList j) (scale:ℚ)
  rw [coeff_length j] at h
  push_cast at h
  change approximant j x = _ at h
  change |(∑ n ∈ range 19, dcoeff j n*t^n) - approximant j x| ≤ _
  rw [h,← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ range 19, |dcoeff j n*t^n - (rationalCoeff (coeffList j) (scale:ℚ) n:ℝ)*x^n| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ range 19, (1/100000000:ℝ) := by
      apply sum_le_sum
      intro n hn
      have hh := hc j ⟨n,mem_range.mp hn⟩
      have he : t^n = (441/40000:ℝ)^n*x^n := by
        rw [← mul_pow]
        dsimp [x]
        congr 1
        ring
      rw [he,show dcoeff j n*((441/40000:ℝ)^n*x^n)-(rationalCoeff (coeffList j) (scale:ℚ) n:ℝ)*x^n =
         (dcoeff j n*(441/40000:ℝ)^n-(rationalCoeff (coeffList j) (scale:ℚ) n:ℝ))*x^n by ring,abs_mul,abs_of_nonneg (pow_nonneg hx _)]
      exact (mul_le_mul hh (pow_le_one₀ hx hx1) (by positivity) (by norm_num)).trans_eq (by ring)
    _ = _ := by norm_num

def eps (j : ℕ) : ℝ := match j with
  | 0 => 1/1000000 | 1 => 1/1000000 | 2 => 1/100000
  | 3 => 1/10000 | 4 => 1/1000 | _ => 0

theorem remainder_plus_rounding (j : Fin 5) :
    (8/7:ℝ)*endpointMajor j 19+19/100000000 ≤ eps j := by
  fin_cases j <;> norm_num [endpointMajor,eps,Nat.ascFactorial_succ]

theorem analyticS_approx_error (j : Fin 5) (hc : coeffAccuracy) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤441/40000) :
    |iteratedDeriv j analyticS t - approximant j (t/(441/40000))| ≤ eps j := by
  have hr := compact_remainder (j := j.val) (by omega) ht ht1
  have ha := finite_approx_error j hc ht ht1
  let P := ∑ n ∈ range 19, dcoeff j n*t^n
  calc
    _ = |(iteratedDeriv j analyticS t-P)+(P-approximant j (t/(441/40000)))| := by ring_nf
    _ ≤ |iteratedDeriv j analyticS t-P|+|P-approximant j (t/(441/40000))| := abs_add_le ..
    _ ≤ (8/7:ℝ)*endpointMajor j 19+19/100000000 := add_le_add hr ha
    _ ≤ _ := remainder_plus_rounding j

open ThetaConcavity.Compact ThetaConcavity.Interval in
theorem compact_negative_of_coeff_accuracy (hc : coeffAccuracy) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤441/40000) : D3 analyticS t < 0 := by
  let x := t/(441/40000)
  have hx : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := by dsimp [x]; linarith
  let a0 := iteratedDeriv 0 analyticS t
  let b0 := approximant 0 x
  let u0 : ℝ := 45/100
  let e0 : ℝ := 1/1000000
  let V0 := u0+e0
  have hb0 : |b0| ≤ u0 := by
    simpa [b0,u0,sizes] using approx_abs (⟨0,by decide⟩ : Fin 5) hx hx1
  have he0 : |a0-b0| ≤ e0 := by
    simpa [a0,b0,e0,eps,x] using analyticS_approx_error (⟨0,by decide⟩ : Fin 5) hc ht ht1
  have ha0 : |a0| ≤ V0 := by
    rw [show a0=(a0-b0)+b0 by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hbV0 : |b0| ≤ V0 := hb0.trans (le_add_of_nonneg_right (by norm_num [e0]))
  let a1 := iteratedDeriv 1 analyticS t
  let b1 := approximant 1 x
  let u1 : ℝ := 1674/100
  let e1 : ℝ := 1/1000000
  let V1 := u1+e1
  have hb1 : |b1| ≤ u1 := by
    simpa [b1,u1,sizes] using approx_abs (⟨1,by decide⟩ : Fin 5) hx hx1
  have he1 : |a1-b1| ≤ e1 := by
    simpa [a1,b1,e1,eps,x] using analyticS_approx_error (⟨1,by decide⟩ : Fin 5) hc ht ht1
  have ha1 : |a1| ≤ V1 := by
    rw [show a1=(a1-b1)+b1 by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hbV1 : |b1| ≤ V1 := hb1.trans (le_add_of_nonneg_right (by norm_num [e1]))
  let a2 := iteratedDeriv 2 analyticS t
  let b2 := approximant 2 x
  let u2 : ℝ := 54145/100
  let e2 : ℝ := 1/100000
  let V2 := u2+e2
  have hb2 : |b2| ≤ u2 := by
    simpa [b2,u2,sizes] using approx_abs (⟨2,by decide⟩ : Fin 5) hx hx1
  have he2 : |a2-b2| ≤ e2 := by
    simpa [a2,b2,e2,eps,x] using analyticS_approx_error (⟨2,by decide⟩ : Fin 5) hc ht ht1
  have ha2 : |a2| ≤ V2 := by
    rw [show a2=(a2-b2)+b2 by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hbV2 : |b2| ≤ V2 := hb2.trans (le_add_of_nonneg_right (by norm_num [e2]))
  let a3 := iteratedDeriv 3 analyticS t
  let b3 := approximant 3 x
  let u3 : ℝ := 1352954/100
  let e3 : ℝ := 1/10000
  let V3 := u3+e3
  have hb3 : |b3| ≤ u3 := by
    simpa [b3,u3,sizes] using approx_abs (⟨3,by decide⟩ : Fin 5) hx hx1
  have he3 : |a3-b3| ≤ e3 := by
    simpa [a3,b3,e3,eps,x] using analyticS_approx_error (⟨3,by decide⟩ : Fin 5) hc ht ht1
  have ha3 : |a3| ≤ V3 := by
    rw [show a3=(a3-b3)+b3 by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hbV3 : |b3| ≤ V3 := hb3.trans (le_add_of_nonneg_right (by norm_num [e3]))
  let a4 := iteratedDeriv 4 analyticS t
  let b4 := approximant 4 x
  let u4 : ℝ := 20963925/100
  let e4 : ℝ := 1/1000
  let V4 := u4+e4
  have hb4 : |b4| ≤ u4 := by
    simpa [b4,u4,sizes] using approx_abs (⟨4,by decide⟩ : Fin 5) hx hx1
  have he4 : |a4-b4| ≤ e4 := by
    simpa [a4,b4,e4,eps,x] using analyticS_approx_error (⟨4,by decide⟩ : Fin 5) hc ht ht1
  have ha4 : |a4| ≤ V4 := by
    rw [show a4=(a4-b4)+b4 by ring]
    exact (abs_add_le ..).trans (by linarith)
  have hbV4 : |b4| ≤ V4 := hb4.trans (le_add_of_nonneg_right (by norm_num [e4]))
  let E0 := e0*V2*V4+V0*e2*V4+V0*V2*e4
  have htr0 : |a0*a2*a4-b0*b2*b4| ≤ E0 :=
    triple_error a0 a2 a4 b0 b2 b4 V0 V2 V4 e0 e2 e4
      ha0 ha2 ha4 hbV0 hbV2 hbV4 he0 he2 he4
  have hB0 := abs_le.mp htr0
  let E1 := e1*V2*V3+V1*e2*V3+V1*V2*e3
  have htr1 : |a1*a2*a3-b1*b2*b3| ≤ E1 :=
    triple_error a1 a2 a3 b1 b2 b3 V1 V2 V3 e1 e2 e3
      ha1 ha2 ha3 hbV1 hbV2 hbV3 he1 he2 he3
  have hB1 := abs_le.mp htr1
  let E2 := e0*V3*V3+V0*e3*V3+V0*V3*e3
  have htr2 : |a0*a3*a3-b0*b3*b3| ≤ E2 :=
    triple_error a0 a3 a3 b0 b3 b3 V0 V3 V3 e0 e3 e3
      ha0 ha3 ha3 hbV0 hbV3 hbV3 he0 he3 he3
  have hB2 := abs_le.mp htr2
  let E3 := e1*V1*V4+V1*e1*V4+V1*V1*e4
  have htr3 : |a1*a1*a4-b1*b1*b4| ≤ E3 :=
    triple_error a1 a1 a4 b1 b1 b4 V1 V1 V4 e1 e1 e4
      ha1 ha1 ha4 hbV1 hbV1 hbV4 he1 he1 he4
  have hB3 := abs_le.mp htr3
  let E4 := e2*V2*V2+V2*e2*V2+V2*V2*e2
  have htr4 : |a2*a2*a2-b2*b2*b2| ≤ E4 :=
    triple_error a2 a2 a2 b2 b2 b2 V2 V2 V2 e2 e2 e2
      ha2 ha2 ha2 hbV2 hbV2 hbV2 he2 he2 he2
  have hB4 := abs_le.mp htr4
  have htotal : E0+2*E1+E2+E3+E4 < 1000 := by
    norm_num [E0,E1,E2,E3,E4,V0,V1,V2,V3,V4,u0,u1,u2,u3,u4,e0,e1,e2,e3,e4]
  have hp : hankel3 b0 b1 b2 b3 b4 ≤ -212578 := approx_det_upper hx hx1
  change hankel3 a0 a1 a2 a3 a4 < 0
  simp [hankel3,Matrix.det_fin_three] at hp ⊢
  linarith only [hp,htotal,hB0.1,hB0.2,hB1.1,hB1.2,hB2.1,hB2.2,hB3.1,hB3.2,hB4.1,hB4.2]

end
end ThetaConcavity.Taylor
