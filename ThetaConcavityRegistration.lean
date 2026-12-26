module

public import MomentIntegrate

@[expose] public section
namespace ThetaConcavityRegistration
open Real Matrix MeasureTheory Set
noncomputable section

/-- The even Jacobi theta kernel in equation (1) of the published paper. -/
def Phi (r : ℝ) : ℝ := ∑' n : ℕ, Real.pi * ((n+1:ℕ):ℝ)^2 *
  ((Nat.cast (2:ℕ):ℝ)*Real.pi*((n+1:ℕ):ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*r)-(Nat.cast (3:ℕ):ℝ)) *
    Real.exp ((Nat.cast (5:ℕ):ℝ)*r-Real.pi*((n+1:ℕ):ℝ)^2 * Real.exp ((Nat.cast (4:ℕ):ℝ)*r))

/-- Square-root parametrization, equation (2). -/
def S (t : ℝ) : ℝ := Phi (sqrt t)

/-- Turán function, equation (2). -/
def F (t : ℝ) : ℝ := (iteratedDeriv 1 S t)^2-S t*iteratedDeriv 2 S t

/-- Third Hankel determinant in the derivatives of S. -/
def D3 (t : ℝ) : ℝ :=
    (!![S t,iteratedDeriv 1 S t,iteratedDeriv 2 S t;
         iteratedDeriv 1 S t,iteratedDeriv 2 S t,iteratedDeriv 3 S t;
         iteratedDeriv 2 S t,iteratedDeriv 3 S t,iteratedDeriv 4 S t] : Matrix (Fin 3) (Fin 3) ℝ).det

theorem kernel_positive (t : ℝ) (_ht : 0≤t) : 0<S t := by
  exact ThetaConcavity.S_pos t

theorem turan_positive (t : ℝ) (ht : 0<t) : 0<F t := by
  have h := ThetaConcavity.theta_turan_global_positive ht.le
  rw [ThetaConcavity.turan_eventually_eq (ThetaConcavity.Sfull_eventually_eq_S ht)] at h
  exact h

theorem determinant_negative (t : ℝ) (ht : 0<t) : D3 t<0 := by
  have h := ThetaConcavity.theta_global_D3_negative ht.le
  rw [ThetaConcavity.D3_eventually_eq (ThetaConcavity.Sfull_eventually_eq_S ht)] at h
  exact h

/-- The main theorem (Theorem 1.1). -/
theorem strict_log_turan_concavity (t : ℝ) (ht : 0<t) :
    iteratedDeriv 2 (fun u => log (F u)) t<0 := by
  exact ThetaConcavity.theta_strict_log_concavity ht

/-- The normalized moments and their second-order Turán differences (Corollary 1.3). -/
def b (k : ℕ) : ℝ := ∫ u in Set.Ioi (0:ℝ), u^(2*k)*Phi u

def gamma (k : ℕ) : ℝ := ((k.factorial:ℝ)/((2*k).factorial:ℝ))*b k

def T (k : ℕ) : ℝ := (gamma k)^2-gamma (k-1)*gamma (k+1)

/-- Analytic continuation at zero using the even Taylor coefficients of Φ. -/
def Sseries (t : ℝ) : ℝ :=
  ∑' k : ℕ, (iteratedDeriv (2*k) Phi 0/((2*k).factorial:ℝ))*t^k

def Sextend (t : ℝ) : ℝ := if 0≤t then S t else Sseries t

def D5 (t : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 5 => iteratedDeriv (i.val+j.val) Sextend t).det


theorem moment_integrable (k : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ=>u^(2*k)*Phi u) (Set.Ioi 0) := by
  apply (ThetaConcavity.pow_sqKernel_integrable (2*k) 0 (by decide)).congr_fun _ measurableSet_Ioi
  intro u hu
  change u^(2*k)*ThetaConcavity.sqKernel 0 u = u^(2*k)*Phi u
  rw [ThetaConcavity.sqKernel0_eq hu]
  rfl

theorem double_turan (k : ℕ) (hk : 2≤k) :
    0≤(T k)^2-T (k-1)*T (k+1) := by
  exact ThetaConcavity.actual_double_turan k hk

private theorem Sseries_eq : Sseries = ThetaConcavity.ComplexAnalysis.analyticS := by
  funext t
  unfold Sseries ThetaConcavity.ComplexAnalysis.analyticS
  apply tsum_congr
  intro k
  change iteratedDeriv (2*k) ThetaLevelNine.Analysis.phi 0/((2*k).factorial:ℝ)*t^k = _
  rw [← ThetaConcavity.ComplexAnalysis.evenCoeff_phi_deriv k]
  have hn : ((2*k).factorial:ℝ) ≠ 0 := by positivity
  field_simp

private theorem Sextend_eq : Sextend = ThetaConcavity.Sfull := by
  unfold Sextend ThetaConcavity.Sfull
  rw [Sseries_eq]
  rfl

theorem rank_five_interval :
    -(332228:ℝ)*10^18 ≤ D5 0 ∧ D5 0 ≤ -(332227:ℝ)*10^18 := by
  unfold D5
  rw [Sextend_eq]
  exact ThetaConcavity.rankFive_at_zero

theorem rank_five_local_negative : ∃ η : ℝ, 0<η ∧
    ∀ t : ℝ, 0≤t → t<η → D5 t<0 := by
  unfold D5
  rw [Sextend_eq]
  exact ThetaConcavity.rankFive_local_negative

/-- The actual analytic continuation needed for the derivative determinant at zero. -/
def D3extend (t : ℝ) : ℝ :=
    (!![Sextend t,iteratedDeriv 1 Sextend t,iteratedDeriv 2 Sextend t;
         iteratedDeriv 1 Sextend t,iteratedDeriv 2 Sextend t,iteratedDeriv 3 Sextend t;
         iteratedDeriv 2 Sextend t,iteratedDeriv 3 Sextend t,iteratedDeriv 4 Sextend t] : Matrix (Fin 3) (Fin 3) ℝ).det

def Fextend (t : ℝ) : ℝ :=
    (iteratedDeriv 1 Sextend t)^2-Sextend t*iteratedDeriv 2 Sextend t

/-- Equation (5) including its analytic endpoint t=0. -/
theorem determinant_negative_extended (t : ℝ) (ht : 0≤t) : D3extend t<0 := by
  unfold D3extend
  rw [Sextend_eq]
  exact ThetaConcavity.theta_global_D3_negative ht

/-- Positivity for the same analytic extension, including its endpoint. -/
theorem turan_positive_extended (t : ℝ) (ht : 0≤t) : 0<Fextend t := by
  unfold Fextend
  rw [Sextend_eq]
  exact ThetaConcavity.theta_turan_global_positive ht


end
end ThetaConcavityRegistration
