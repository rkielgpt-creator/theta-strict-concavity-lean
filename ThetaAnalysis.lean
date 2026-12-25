module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Tactic

@[expose] public section

namespace ThetaLevelNine.Analysis
open Polynomial Real Set Filter
noncomputable section

-- A single mode, with the scalar parameter factored out for arbitrary polynomial orders.
def q (m : ℕ) (u : ℝ) : ℝ := Real.pi * (m:ℝ)^2 * Real.exp (4*u)

def mode (a : ℝ) (P : ℝ[X]) (m : ℕ) (u : ℝ) : ℝ :=
  Real.exp (a*u-q m u) * P.eval (q m u)

def step (a : ℝ) (P : ℝ[X]) : ℝ[X] := C 4*X*P.derivative+(C a-C 4*X)*P

theorem q_deriv (m : ℕ) (u : ℝ) : HasDerivAt (q m) (4*q m u) u := by
  have h := ((hasDerivAt_id u).const_mul (4:ℝ)).exp.const_mul (Real.pi*(m:ℝ)^2)
  convert h using 1
  · funext y; rfl
  · simp [q]; ring

theorem mode_deriv (a : ℝ) (P : ℝ[X]) (m : ℕ) (u : ℝ) :
    HasDerivAt (mode a P m) (mode a (step a P) m u) u := by
  have h1 := (((hasDerivAt_id u).const_mul a).sub (q_deriv m u)).exp
  have h2 := (P.hasDerivAt (q m u)).comp u (q_deriv m u)
  convert h1.mul h2 using 1
  · rfl
  · simp [mode,step]
    ring

-- A degree-independent uniform bound for polynomial evaluation on a scaled interval.
theorem eval_bound (P : ℝ[X]) (C0 x M : ℝ) (hC : 1 ≤ C0) (hM : 1 ≤ M)
    (hx0 : 0 ≤ x) (hx : x ≤ C0*M^2) :
    |P.eval x| ≤ (∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j| * C0^j) * M^(2*P.natDegree) := by
  rw [P.eval_eq_sum_range]
  calc
    |∑ i ∈ Finset.range (P.natDegree+1), P.coeff i*x^i| ≤
        ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i*x^i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree+1), (|P.coeff i| * C0^i)*M^(2*P.natDegree) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ P.natDegree := by simpa using hi
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
      have hb : x^i ≤ C0^i*M^(2*P.natDegree) := calc
        x^i ≤ (C0*M^2)^i := pow_le_pow_left₀ hx0 hx _
        _ = C0^i*M^(2*i) := by rw [mul_pow,pow_mul]
        _ ≤ C0^i*M^(2*P.natDegree) := by
          gcongr
      calc
        |P.coeff i| * x^i ≤ |P.coeff i| * (C0^i*M^(2*P.natDegree)) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_mul]

-- Uniform summability on each bounded open interval, for every polynomial order.
theorem mode_majorant (a : ℝ) (P : ℝ[X]) (u : ℝ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n y, y ∈ Ioo (u-1) (u+1) →
      ‖mode a P (n+1) y‖ ≤ b n := by
  let c : ℝ := Real.pi * exp (4*(u-1))
  let C0 : ℝ := max 1 (Real.pi * exp (4*(u+1)))
  let A : ℝ := ∑ j ∈ Finset.range (P.natDegree+1), |P.coeff j| * C0^j
  let E : ℝ := exp (|a| * (|u|+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 1 ≤ C0 := le_max_left _ _
  have hA : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let b : ℕ → ℝ := fun n => (E*A)*((n+1:ℕ):ℝ)^(2*P.natDegree) * exp (-c*((n+1:ℕ):ℝ))
  refine ⟨b, ?_, ?_⟩
  · have h := (Real.summable_pow_mul_exp_neg_nat_mul (2*P.natDegree) hc).comp_injective Nat.succ_injective
    have hh := h.mul_left (E*A)
    simpa [b,Function.comp_def,mul_assoc,Nat.succ_eq_add_one] using hh
  · intro n y hy
    let M : ℝ := ((n+1:ℕ):ℝ)
    have hM : 1 ≤ M := by dsimp [M]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hy1 : |y| ≤ |u|+1 := by
      apply abs_le.mpr
      constructor <;> linarith [hy.1,hy.2,le_abs_self u,neg_abs_le u]
    have hay : a*y ≤ |a| * (|u|+1) := calc
      a*y ≤ |a*y| := le_abs_self _
      _ = |a| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hy1 (abs_nonneg _)
    have hq0 : 0 ≤ q (n+1) y := by dsimp [q]; positivity
    have hq_hi : q (n+1) y ≤ C0*M^2 := by
      calc
        q (n+1) y = (Real.pi * exp (4*y))*M^2 := by dsimp [q,M]; ring
        _ ≤ (Real.pi * exp (4*(u+1)))*M^2 := by
          gcongr
          exact le_of_lt hy.2
        _ ≤ C0*M^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hq_lo : c*M ≤ q (n+1) y := calc
      c*M ≤ c*M^2 := by
        gcongr
        nlinarith [sq_nonneg (M-1)]
      _ = (Real.pi*M^2)*exp (4*(u-1)) := by dsimp [c]; ring
      _ ≤ q (n+1) y := by
        change (Real.pi*M^2)*exp (4*(u-1)) ≤ (Real.pi*M^2)*exp (4*y)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.1])) (by positivity)
    have hexp : exp (a*y-q (n+1) y) ≤ E*exp (-c*M) := by
      rw [show E*exp (-c*M) = exp (|a| * (|u|+1)-c*M) by dsimp [E]; rw [← exp_add]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by linarith)
    have hp := eval_bound P C0 (q (n+1) y) M hC hM hq0 hq_hi
    rw [Real.norm_eq_abs,mode,abs_mul,abs_of_nonneg (exp_nonneg _)]
    calc
      exp (a*y-q (n+1) y)*|P.eval (q (n+1) y)| ≤
          (E*exp (-c*M))*(A*M^(2*P.natDegree)) := by
        apply mul_le_mul hexp hp (abs_nonneg _) (by positivity)
      _ = b n := by dsimp [b,M]; ring

theorem mode_summable (a : ℝ) (P : ℝ[X]) (u : ℝ) :
    Summable (fun n : ℕ => mode a P (n+1) u) := by
  obtain ⟨b,hb,hbd⟩ := mode_majorant a P u
  exact hb.of_norm_bounded (fun n => hbd n u (by constructor <;> linarith))

def series (a : ℝ) (P : ℝ[X]) (u : ℝ) : ℝ := ∑' n : ℕ, mode a P (n+1) u

theorem series_deriv (a : ℝ) (P : ℝ[X]) (u : ℝ) :
    HasDerivAt (series a P) (series a (step a P) u) u := by
  obtain ⟨b,hb,hbd⟩ := mode_majorant a (step a P) u
  exact hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => mode_deriv a P (n+1) y) hbd
    (show u ∈ Ioo (u-1) (u+1) by constructor <;> linarith)
    (mode_summable a P u) (by constructor <;> linarith)

-- Jacobi's modular transformation supplies parity, using only Mathlib's canonical theorem.
def tau (u : ℝ) : UpperHalfPlane := ⟨(Real.exp (4*u):ℂ)*Complex.I, by
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re]
  simp [Real.exp_pos]⟩

theorem tau_neg (u : ℝ) : (ModularGroup.S • tau u : UpperHalfPlane) = tau (-u) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.modular_S_smul]
  change (-((Real.exp (4*u):ℂ)*Complex.I))⁻¹ = (Real.exp (4*(-u)):ℂ)*Complex.I
  have he : Real.exp (4*(-u)) = (Real.exp (4*u))⁻¹ := by
    rw [show 4*(-u) = -(4*u) by ring, Real.exp_neg]
  rw [he,Complex.ofReal_inv]
  have hn : (Real.exp (4*u):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [← neg_inv, mul_inv_rev]
  rw [Complex.inv_I]
  ring

theorem theta_transform (u : ℝ) : jacobiTheta (tau (-u):ℂ) =
    (Real.exp (2*u):ℂ) * jacobiTheta (tau u:ℂ) := by
  rw [← tau_neg u,jacobiTheta_S_smul]
  congr 1
  change (-Complex.I * ((Real.exp (4*u):ℂ)*Complex.I)) ^ (1/2:ℂ) = (Real.exp (2*u):ℂ)
  rw [show -Complex.I * ((Real.exp (4*u):ℂ)*Complex.I) = (Real.exp (4*u):ℂ) by
    calc
      _ = -(Real.exp (4*u):ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; ring]
  rw [← Complex.ofReal_cpow (Real.exp_nonneg _) (1/2:ℝ)]
  congr 1
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  ring

def G (u : ℝ) : ℝ := Real.exp u * (jacobiTheta (tau u:ℂ)).re

theorem G_even (u : ℝ) : G (-u) = G u := by
  rw [G,G,theta_transform,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_assoc,← exp_add]
  congr 1
  ring


theorem G_eq_series (u : ℝ) : G u = Real.exp u + 2*series 1 1 u := by
  have hτ : 0 < (tau u : ℂ).im := (tau u).2
  have hterm (n : ℕ) : Complex.exp (Real.pi*Complex.I*((n:ℂ)+1)^2*(tau u:ℂ)) =
      (Real.exp (-q (n+1) u):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    change (Real.pi:ℂ)*Complex.I*((n:ℂ)+1)^2*((Real.exp (4*u):ℂ)*Complex.I) = ((-q (n+1) u:ℝ):ℂ)
    simp only [q,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one]
    rw [show (Real.pi:ℂ)*Complex.I*((n:ℂ)+1)^2*((Real.exp (4*u):ℂ)*Complex.I) =
      (Real.pi:ℂ)*((n:ℂ)+1)^2*(Real.exp (4*u):ℂ)*(Complex.I*Complex.I) by ring]
    rw [Complex.I_mul_I]; push_cast; ring
  rw [G,jacobiTheta_eq_tsum_nat hτ]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  norm_num [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  have hs : series 1 1 u = Real.exp u * ∑' n : ℕ, Real.exp (-q (n+1) u) := by
    unfold series
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    simp [mode,sub_eq_add_neg,Real.exp_add]
  rw [hs]
  ring

theorem series_sub (a : ℝ) (P R : ℝ[X]) (u : ℝ) :
    series a (P-R) u = series a P u - series a R u := by
  unfold series
  rw [← (mode_summable a P u).tsum_sub (mode_summable a R u)]
  apply tsum_congr
  intro n
  simp [mode,mul_sub]

theorem series_C_mul (a c : ℝ) (P : ℝ[X]) (u : ℝ) :
    series a (C c*P) u = c*series a P u := by
  unfold series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp [mode]
  ring

theorem G_deriv (u : ℝ) : HasDerivAt G (Real.exp u+2*series 1 (step 1 1) u) u := by
  convert (Real.hasDerivAt_exp u).add ((series_deriv 1 1 u).const_mul 2) using 1
  funext x
  exact G_eq_series x

theorem G_deriv2 (u : ℝ) : deriv (deriv G) u = Real.exp u+2*series 1 (step 1 (step 1 1)) u := by
  have he : deriv G = fun u => Real.exp u+2*series 1 (step 1 1) u := by
    funext x; exact (G_deriv x).deriv
  rw [he]
  exact ((Real.hasDerivAt_exp u).add ((series_deriv 1 (step 1 1) u).const_mul 2)).deriv

def phi (u : ℝ) : ℝ := ∑' n : ℕ, Real.pi * ((n+1:ℕ):ℝ)^2 *
  ((Nat.cast (2:ℕ):ℝ)*Real.pi*((n+1:ℕ):ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*u)-(Nat.cast (3:ℕ):ℝ)) *
    Real.exp ((Nat.cast (5:ℕ):ℝ)*u-Real.pi*((n+1:ℕ):ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*u))

theorem phi_eq_series (u : ℝ) : phi u = series 1 (X*(C 2*X-C 3)) u := by
  unfold phi series
  apply tsum_congr
  intro n
  simp [mode,q]
  rw [show 5*u-Real.pi*((n:ℝ)+1)^2*exp (4*u) = (u-Real.pi*((n:ℝ)+1)^2*exp (4*u))+4*u by ring]
  rw [Real.exp_add]
  ring

theorem phi_G (u : ℝ) : deriv (deriv G) u - G u = 16*phi u := by
  rw [G_deriv2,G_eq_series,phi_eq_series]
  have he : step 1 (step 1 1)-1 = C 8 * (X*(C 2*X-C 3)) := by
    norm_num [step,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_add,Polynomial.C_ofNat]
    ring
  have hs := series_sub 1 (step 1 (step 1 1)) 1 u
  rw [he,series_C_mul] at hs
  linarith

theorem deriv_G_odd (u : ℝ) : deriv G (-u) = -deriv G u := by
  have h : (fun x => G (-x)) = G := funext G_even
  have hd := deriv_comp_neg G u
  rw [h] at hd
  linarith

theorem deriv2_G_even (u : ℝ) : deriv (deriv G) (-u) = deriv (deriv G) u := by
  have h : (fun x => deriv G (-x)) = fun x => (-1:ℝ)*deriv G x := by
    funext x; rw [deriv_G_odd]; ring
  have hd := deriv_comp_neg (deriv G) u
  rw [h,deriv_const_mul] at hd
  · linarith
  · have he : deriv G = fun u => Real.exp u+2*series 1 (step 1 1) u := funext fun x => (G_deriv x).deriv
    rw [he]
    exact ((Real.hasDerivAt_exp u).add ((series_deriv 1 (step 1 1) u).const_mul 2)).differentiableAt

theorem phi_even (u : ℝ) : phi (-u) = phi u := by
  have h := phi_G (-u)
  rw [deriv2_G_even,G_even] at h
  linarith [phi_G u]

end
end ThetaLevelNine.Analysis
