module

public import ConcavityAnalysis
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import ExponentialCertificate

@[expose] public section
namespace ThetaConcavity.ComplexAnalysis
open Real Complex Set MeasureTheory
noncomputable section

def qC (m : ℕ) (z : ℂ) : ℂ := (Real.pi:ℂ)*(m:ℂ)^2*Complex.exp (4*z)

def phiMode (m : ℕ) (z : ℂ) : ℂ :=
  (Real.pi:ℂ)*(m:ℂ)^2*(2*qC m z-3)*Complex.exp (5*z-qC m z)

def phiC (z : ℂ) : ℂ := ∑' n : ℕ, phiMode (n+1) z

theorem phiMode_differentiable (m : ℕ) : Differentiable ℂ (phiMode m) := by
  unfold phiMode qC
  fun_prop

theorem exp_four_thirds : Real.exp (4/3) < 4 := by
  by_contra! h
  have h1 : (4:ℝ)^3 ≤ Real.exp (4/3)^3 := pow_le_pow_left₀ (by norm_num) h _
  rw [← Real.exp_nat_mul] at h1
  have hx : (3:ℝ)*(4/3)=4*1 := by ring
  norm_num at hx
  rw [show ((3:ℕ):ℝ)*(4/3)=((4:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul] at h1
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 := pow_le_pow_left₀ (Real.exp_nonneg _) he 4
  norm_num at h1 h2
  linarith

theorem exp_five_thirds : Real.exp (5/3) < 6 := by
  by_contra! h
  have h1 : (6:ℝ)^3 ≤ Real.exp (5/3)^3 := pow_le_pow_left₀ (by norm_num) h _
  rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(5/3)=((5:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul] at h1
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 := pow_le_pow_left₀ (Real.exp_nonneg _) he 5
  norm_num at h1 h2
  linarith

theorem exp_three : Real.exp 3 < 21 := by
  rw [show (3:ℝ)=((3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  have he : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  exact (pow_le_pow_left₀ (Real.exp_nonneg _) he 3).trans_lt (by norm_num)

theorem realimag_bounds {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    |z.re| ≤ 1/3 ∧ |z.im| ≤ 1/3 :=
  ⟨(Complex.abs_re_le_norm z).trans hz,(Complex.abs_im_le_norm z).trans hz⟩

theorem exp_re_lower {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    (1/36:ℝ) ≤ (Complex.exp (4*z)).re := by
  have hb := realimag_bounds hz
  have hr := abs_le.mp hb.1
  have hi := abs_le.mp hb.2
  have hcos : (1/9:ℝ) ≤ Real.cos (4*z.im) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 4*z.im)
    nlinarith [mul_nonneg (show 0 ≤ 1/3-z.im by linarith [hi.2]) (show 0 ≤ 1/3+z.im by linarith [hi.1])]
  have he : (1/4:ℝ) ≤ Real.exp (4*z.re) := by
    have h1 : Real.exp (-(4/3)) ≤ Real.exp (4*z.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (1/4:ℝ) ≤ Real.exp (-(4/3)) := by
      rw [Real.exp_neg]
      exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by simpa using exp_four_thirds.le)
    exact h2.trans h1
  rw [Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  calc
    _ = (1/4:ℝ)*(1/9) := by norm_num
    _ ≤ _ := mul_le_mul he hcos (by norm_num) (Real.exp_nonneg _)

theorem qC_re_lower (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    Real.pi*(m:ℝ)^2/36 ≤ (qC m z).re := by
  have hq : qC m z = ((Real.pi*(m:ℝ)^2:ℝ):ℂ)*Complex.exp (4*z) := by
    unfold qC
    push_cast
    rfl
  rw [hq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h := mul_le_mul_of_nonneg_left (exp_re_lower hz) (show 0 ≤ Real.pi*(m:ℝ)^2 by positivity)
  linarith

theorem exp_mode_decay (m : ℕ) :
    Real.exp (-Real.pi*(m:ℝ)^2/36) ≤ (12/13:ℝ)^(m^2) := by
  have he : (13/12:ℝ) ≤ Real.exp (Real.pi/36) := by
    linarith [Real.add_one_le_exp (Real.pi/36), Real.pi_gt_three]
  have hi : (Real.exp (Real.pi/36))⁻¹ ≤ (12/13:ℝ) := by
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by simpa using he)
  calc
    _ = Real.exp (-((m^2:ℕ):ℝ)*(Real.pi/36)) := by push_cast; congr 1; ring
    _ = (Real.exp (Real.pi/36))⁻¹^(m^2) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hi _

def complexMajor (m : ℕ) : ℝ := (672*(m:ℝ)^4+72*(m:ℝ)^2)*(12/13:ℝ)^(m^2)

theorem complexMajor_nonneg (m : ℕ) : 0 ≤ complexMajor m := by
  unfold complexMajor
  positivity

theorem phiMode_bound (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    ‖phiMode m z‖ ≤ complexMajor m := by
  have h := qC_re_lower m hz
  have hr := (abs_le.mp (realimag_bounds hz).1).2
  have hdecay := exp_mode_decay m
  have e9 : Real.exp (9*z.re-(qC m z).re) ≤ 21*(12/13:ℝ)^(m^2) := by
    calc
      _ ≤ Real.exp (3-Real.pi*(m:ℝ)^2/36) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 3 * Real.exp (-Real.pi*(m:ℝ)^2/36) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul exp_three.le hdecay (Real.exp_nonneg _) (by norm_num)
  have e5 : Real.exp (5*z.re-(qC m z).re) ≤ 6*(12/13:ℝ)^(m^2) := by
    calc
      _ ≤ Real.exp (5/3-Real.pi*(m:ℝ)^2/36) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (5/3)*Real.exp (-Real.pi*(m:ℝ)^2/36) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul exp_five_thirds.le hdecay (Real.exp_nonneg _) (by norm_num)
  have hexpand : phiMode m z =
      (2*(Real.pi:ℂ)^2*(m:ℂ)^4)*Complex.exp (9*z-qC m z) -
        (3*(Real.pi:ℂ)*(m:ℂ)^2)*Complex.exp (5*z-qC m z) := by
    unfold phiMode
    rw [show 9*z-qC m z = 4*z+(5*z-qC m z) by ring,Complex.exp_add]
    unfold qC
    ring
  rw [hexpand]
  calc
    _ ≤ ‖(2*(Real.pi:ℂ)^2*(m:ℂ)^4)*Complex.exp (9*z-qC m z)‖ +
        ‖(3*(Real.pi:ℂ)*(m:ℂ)^2)*Complex.exp (5*z-qC m z)‖ := norm_sub_le ..
    _ = (2*Real.pi^2*(m:ℝ)^4)*Real.exp (9*z.re-(qC m z).re) +
        (3*Real.pi*(m:ℝ)^2)*Real.exp (5*z.re-(qC m z).re) := by
      simp [norm_mul,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.sub_re,abs_of_nonneg Real.pi_pos.le]
    _ ≤ (2*(4:ℝ)^2*(m:ℝ)^4)*(21*(12/13:ℝ)^(m^2)) +
        (3*4*(m:ℝ)^2)*(6*(12/13:ℝ)^(m^2)) := by
      gcongr <;> try exact Real.pi_lt_four.le
    _ = _ := by unfold complexMajor; ring

theorem complexMajor_summable : Summable complexMajor := by
  have h4 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 4
    (r := (12/13:ℝ)) (by norm_num [Real.norm_eq_abs])
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
    (r := (12/13:ℝ)) (by norm_num [Real.norm_eq_abs])
  have hs := (h4.mul_left (672:ℝ)).add (h2.mul_left (72:ℝ))
  apply Summable.of_nonneg_of_le complexMajor_nonneg _ hs
  intro m
  unfold complexMajor
  have hh : (12/13:ℝ)^(m^2) ≤ (12/13:ℝ)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simpa [pow_two] using Nat.le_mul_self m)
  calc
    _ ≤ (672*(m:ℝ)^4+72*(m:ℝ)^2)*(12/13:ℝ)^m :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem complexMajor_ratio {m : ℕ} (hm : 14 ≤ m) :
    complexMajor (m+1) ≤ complexMajor m/2 := by
  have hm' : (14:ℝ) ≤ m := by exact_mod_cast hm
  have hstep : ((m+1:ℕ):ℝ) ≤ (15/14:ℝ)*m := by push_cast; linarith
  have h4 : ((m+1:ℕ):ℝ)^4 ≤ (15/14:ℝ)^4*(m:ℝ)^4 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hstep 4
  have h2 : ((m+1:ℕ):ℝ)^2 ≤ (15/14:ℝ)^4*(m:ℝ)^2 := by
    calc
      _ ≤ (15/14:ℝ)^2*(m:ℝ)^2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hstep 2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hr : (12/13:ℝ)^(2*m+1) ≤ (12/13:ℝ)^29 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold complexMajor
  rw [show (m+1)^2=m^2+(2*m+1) by ring, pow_add]
  calc
    _ ≤ ((15/14:ℝ)^4*(672*(m:ℝ)^4+72*(m:ℝ)^2))*((12/13:ℝ)^(m^2)*(12/13:ℝ)^29) := by
      apply mul_le_mul
      · linarith
      · exact mul_le_mul_of_nonneg_left hr (by positivity)
      · positivity
      · positivity
    _ = ((15/14:ℝ)^4*(12/13:ℝ)^29)*((672*(m:ℝ)^4+72*(m:ℝ)^2)*(12/13:ℝ)^(m^2)) := by ring
    _ ≤ _ := by
      have hd : (15/14:ℝ)^4*(12/13:ℝ)^29 ≤ 1/2 := by norm_num
      calc
        _ ≤ (1/2:ℝ)*((672*(m:ℝ)^4+72*(m:ℝ)^2)*(12/13:ℝ)^(m^2)) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
        _ = _ := by ring

theorem complexMajor_tail (n : ℕ) :
    complexMajor (n+14) ≤ complexMajor 14*(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = complexMajor ((n+14)+1) := by congr 1 <;> omega
      _ ≤ complexMajor (n+14)/2 := complexMajor_ratio (by omega)
      _ ≤ (complexMajor 14*(1/2:ℝ)^n)/2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem complexMajor_sum_bound : (∑' n : ℕ, complexMajor (n+1)) ≤ 1000000 := by
  have hs : Summable (fun n : ℕ => complexMajor (n+1)) := complexMajor_summable.comp_injective Nat.succ_injective
  have hb : Summable (fun n : ℕ => complexMajor ((n+1)+13)) :=
    complexMajor_summable.comp_injective (fun i j h => by omega)
  rw [← hs.sum_add_tsum_nat_add 13]
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left (complexMajor 14)
  have ht : (∑' n : ℕ, complexMajor (n+13+1)) ≤ 2*complexMajor 14 := by
    calc
      _ ≤ ∑' n : ℕ, complexMajor 14*(1/2:ℝ)^n := by
        apply Summable.tsum_le_tsum
        · intro n
          convert complexMajor_tail n using 2 <;> omega
        · exact complexMajor_summable.comp_injective (fun i j h => by omega)
        · exact hg
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  change (∑ n ∈ Finset.range 13, complexMajor (n+1)) + (∑' n : ℕ, complexMajor (n+13+1)) ≤ _
  apply le_trans (add_le_add le_rfl ht)
  norm_num [Finset.sum_range_succ,complexMajor]

theorem phiC_summable {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    Summable (fun n : ℕ => phiMode (n+1) z) :=
  (complexMajor_summable.comp_injective Nat.succ_injective).of_norm_bounded
    (fun n => phiMode_bound (n+1) hz)

theorem phiC_norm_bound {z : ℂ} (hz : ‖z‖ ≤ 1/3) : ‖phiC z‖ ≤ 1000000 := by
  have hs : Summable (fun n : ℕ => complexMajor (n+1)) :=
    complexMajor_summable.comp_injective Nat.succ_injective
  have hf : Summable (fun n : ℕ => ‖phiMode (n+1) z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => phiMode_bound (n+1) hz) hs
  unfold phiC
  exact (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum
    (fun n => phiMode_bound (n+1) hz) hs).trans complexMajor_sum_bound)

theorem phiC_continuous : ContinuousOn phiC (Metric.closedBall 0 (1/3)) := by
  apply continuousOn_tsum (fun n => (phiMode_differentiable (n+1)).continuous.continuousOn)
    (complexMajor_summable.comp_injective Nat.succ_injective)
  intro n z hz
  exact phiMode_bound (n+1) (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)

theorem phiC_differentiable : DifferentiableOn ℂ phiC (Metric.ball 0 (1/3)) := by
  apply differentiableOn_tsum_of_summable_norm (complexMajor_summable.comp_injective Nat.succ_injective)
      (fun n => (phiMode_differentiable (n+1)).differentiableOn) Metric.isOpen_ball
  intro n z hz
  exact phiMode_bound (n+1) (by simpa [Metric.mem_ball,dist_zero_right] using Metric.ball_subset_closedBall hz)

open ThetaLevelNine.Analysis in
theorem phiC_ofReal (r : ℝ) : phiC (r:ℂ) = (phi r:ℂ) := by
  unfold phiC phi
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp [phiMode,qC,Complex.ofReal_exp]
  push_cast
  ring <;> simp

def R : NNReal := ⟨1/3,by norm_num⟩

def cauchyP : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries phiC 0 R

set_option maxHeartbeats 1000000 in
theorem phiC_analytic_ball : HasFPowerSeriesOnBall phiC cauchyP 0 R := by
  unfold cauchyP
  apply Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (s := ∅) Set.countable_empty phiC_continuous
  · intro z hz
    exact phiC_differentiable.differentiableAt (Metric.isOpen_ball.mem_nhds hz.1)
  · change (0:ℝ) < 1/3; norm_num

theorem contiguous_circle_bound :
    (∫ θ : ℝ in 0..2*Real.pi, ‖phiC (circleMap 0 (1/3) θ)‖) ≤
      2*Real.pi*1000000 := by
  have hmap : Continuous (circleMap 0 (1/3)) := by unfold circleMap; fun_prop
  have hmaps : Set.MapsTo (circleMap 0 (1/3))
      (Set.Icc 0 (2*Real.pi)) (Metric.closedBall 0 (1/3)) := by
    intro x hx
    exact circleMap_mem_closedBall _ (by norm_num) _
  have hc : ContinuousOn (fun θ : ℝ => ‖phiC (circleMap 0 (1/3) θ)‖)
      (Set.Icc 0 (2*Real.pi)) :=
    (phiC_continuous.comp hmap.continuousOn hmaps).norm
  have hle : 0 ≤ 2*Real.pi := by positivity
  have hi : IntervalIntegrable (fun θ : ℝ => ‖phiC (circleMap 0 (1/3) θ)‖) volume 0 (2*Real.pi) := hc.intervalIntegrable_of_Icc hle
  have hn : ∀ θ : ℝ, ‖phiC (circleMap 0 (1/3) θ)‖ ≤ 1000000 := fun θ =>
    phiC_norm_bound (by rw [norm_circleMap_zero]; norm_num)
  calc
    _ ≤ ∫ θ : ℝ in 0..2*Real.pi, (1000000:ℝ) :=
      intervalIntegral.integral_mono_on hle hi intervalIntegrable_const (fun θ _ => hn θ)
    _ = _ := by simp <;> ring

theorem cauchyP_norm (n : ℕ) : ‖cauchyP n‖ ≤ 1000000*(3:ℝ)^n := by
  unfold cauchyP
  have h := norm_cauchyPowerSeries_le phiC 0 (1/3) n
  change ‖cauchyPowerSeries phiC 0 (1/3) n‖ ≤ _
  calc
    _ ≤ _ := h
    _ ≤ ((2*Real.pi)⁻¹*(2*Real.pi*1000000))*|(1/3:ℝ)|⁻¹^n := by
      gcongr
      exact contiguous_circle_bound
    _ = _ := by
      rw [inv_mul_eq_div,show (2*Real.pi*1000000)/(2*Real.pi)=1000000 by field_simp [Real.pi_ne_zero]]
      norm_num

def cauchyCoeff (n : ℕ) : ℂ := cauchyP n (fun _ => 1)

theorem cauchyCoeff_norm (n : ℕ) : ‖cauchyCoeff n‖ ≤ 1000000*(3:ℝ)^n := by
  have h := (cauchyP n).le_opNorm (fun _ => (1:ℂ))
  have h' : ‖cauchyCoeff n‖ ≤ ‖cauchyP n‖ := by simpa only [cauchyCoeff,norm_one,Finset.prod_const_one,mul_one] using h
  exact h'.trans (cauchyP_norm n)

def realCoeff (n : ℕ) : ℝ := (cauchyCoeff n).re

theorem realCoeff_bound (n : ℕ) : |realCoeff n| ≤ 1000000*(3:ℝ)^n :=
  (Complex.abs_re_le_norm _).trans (cauchyCoeff_norm n)

def realP : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ realCoeff

open ThetaLevelNine.Analysis in
theorem phi_real_analytic_ball : HasFPowerSeriesOnBall phi realP 0 R := by
  refine ⟨realP.le_radius_of_bound 1000000 (fun n => ?_),phiC_analytic_ball.r_pos,?_⟩
  · rw [realP,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs]
    change |realCoeff n| *(1/3:ℝ)^n ≤ 1000000
    calc
      _ ≤ (1000000*(3:ℝ)^n)*(1/3)^n :=
        mul_le_mul_of_nonneg_right (realCoeff_bound n) (by positivity)
      _ = _ := by rw [mul_assoc,← mul_pow]; norm_num
  · intro y hy
    have hcy : (y:ℂ) ∈ Metric.eball 0 R := by
      simpa [mem_eball_zero_iff,← coe_nnnorm] using hy
    have h := Complex.hasSum_re (phiC_analytic_ball.hasSum hcy)
    simp only [zero_add, phiC_ofReal, Complex.ofReal_re,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at h
    rw [zero_add]
    convert h using 2
    rw [realP,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,
      ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change realCoeff _ * y^_ = _
    rw [mul_comm]
    rfl

open ThetaLevelNine.Analysis in
theorem realCoeff_deriv (n : ℕ) :
    (n.factorial:ℝ)*realCoeff n = iteratedDeriv n phi 0 := by
  have h := phi_real_analytic_ball.factorial_smul (1:ℝ) n
  rw [realP,FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one,
    nsmul_eq_mul] at h
  exact h

open ThetaLevelNine.Analysis in
theorem realCoeff_odd (n : ℕ) : realCoeff (2*n+1) = 0 := by
  have h := iteratedDeriv_comp_neg (2*n+1) phi (0:ℝ)
  rw [show (fun x => phi (-x)) = phi from funext phi_even, neg_zero,
    pow_add,pow_mul] at h
  norm_num [smul_eq_mul] at h
  have hd := realCoeff_deriv (2*n+1)
  have hf : (0:ℝ) < ((2*n+1).factorial:ℝ) := by positivity
  nlinarith

def evenCoeff (n : ℕ) : ℝ := realCoeff (2*n)

theorem evenCoeff_bound (n : ℕ) : |evenCoeff n| ≤ 1000000*(9:ℝ)^n := by
  simpa [evenCoeff,pow_mul,show (3:ℝ)^2=9 by norm_num] using realCoeff_bound (2*n)

def evenP : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ evenCoeff

def analyticS (t : ℝ) : ℝ := ∑' n : ℕ, evenCoeff n*t^n

def R2 : NNReal := ⟨1/9,by norm_num⟩

theorem analyticS_analytic_ball : HasFPowerSeriesOnBall analyticS evenP 0 R2 := by
  have hr := evenP.le_radius_of_bound (r:=R2) 1000000 (fun n => by
    rw [evenP,FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs]
    change |evenCoeff n| *(1/9:ℝ)^n ≤ 1000000
    calc
      _ ≤ (1000000*(9:ℝ)^n)*(1/9)^n :=
        mul_le_mul_of_nonneg_right (evenCoeff_bound n) (by positivity)
      _ = _ := by rw [mul_assoc,← mul_pow]; norm_num)
  refine ⟨hr,?_,?_⟩
  · exact ENNReal.coe_pos.2 (by change (0:ℝ)<1/9;norm_num)
  · intro y hy
    have hs := evenP.summable (mem_eball_zero_iff.mpr (lt_of_lt_of_le (mem_eball_zero_iff.mp hy) hr))
    rw [zero_add,analyticS]
    simpa only [evenP,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using hs.hasSum

open ThetaLevelNine.Analysis in
set_option maxHeartbeats 1000000 in
theorem analyticS_eq_sqrt {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1/9) :
    analyticS t = phi (Real.sqrt t) := by
  let y := Real.sqrt t
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y^2=t := Real.sq_sqrt ht
  have hy1 : y < 1/3 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y+1/3 by linarith)]
  have hy : y ∈ Metric.eball (0:ℝ) R := by
    rw [mem_eball_zero_iff, enorm_lt_coe]
    exact_mod_cast (show |y| < 1/3 by rwa [abs_of_nonneg hy0])
  have hs := phi_real_analytic_ball.hasSum hy
  simp only [realP,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] at hs
  have he : Summable (fun n : ℕ => realCoeff (2*n)*y^(2*n)) :=
    hs.summable.comp_injective (fun i j h => by omega)
  have ho : Summable (fun n : ℕ => realCoeff (2*n+1)*y^(2*n+1)) := by
    simp [realCoeff_odd,summable_zero]
  have hd := tsum_even_add_odd (f := fun n : ℕ => realCoeff n*y^n) he ho
  simp only [realCoeff_odd,zero_mul,tsum_zero,add_zero] at hd
  rw [analyticS,← hs.tsum_eq,← hd]
  apply tsum_congr
  intro n
  rw [evenCoeff,pow_mul,hy2]

open ThetaLevelNine.Analysis in
theorem evenCoeff_phi_deriv (n : ℕ) :
    ((2*n).factorial:ℝ)*evenCoeff n = iteratedDeriv (2*n) phi 0 :=
  realCoeff_deriv (2*n)

end
end ThetaConcavity.ComplexAnalysis
