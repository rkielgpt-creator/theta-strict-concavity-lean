module

public import Mathlib

/-!
# Independent statement specification for Palomar

This is the Challenge module, not the proof. Palomar explicitly permits
deliberate `sorry` holes in a Challenge:
https://palomar-registry.org/how-to-submit

All ten statements have Solution counterparts in ThetaConcavityRegistration.lean.
The Solution and its imports do not depend on this Challenge. The two added
comparisons express determinant negativity and Turán positivity at the analytic
endpoint. The earlier eight-target audit is preserved in VERIFICATION.md.
Nothing here is an assumed theorem in the proof.
-/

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
  sorry

theorem turan_positive (t : ℝ) (ht : 0<t) : 0<F t := by
  sorry

theorem determinant_negative (t : ℝ) (ht : 0<t) : D3 t<0 := by
  sorry

/-- The main theorem (Theorem 1.1). -/
theorem strict_log_turan_concavity (t : ℝ) (ht : 0<t) :
    iteratedDeriv 2 (fun u => log (F u)) t<0 := by
  sorry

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
  sorry

theorem double_turan (k : ℕ) (hk : 2≤k) :
    0≤(T k)^2-T (k-1)*T (k+1) := by
  sorry

theorem rank_five_interval :
    -(332228:ℝ)*10^18 ≤ D5 0 ∧ D5 0 ≤ -(332227:ℝ)*10^18 := by
  sorry

theorem rank_five_local_negative : ∃ η : ℝ, 0<η ∧
    ∀ t : ℝ, 0≤t → t<η → D5 t<0 := by
  sorry

/-- The actual analytic continuation needed for the derivative determinant at zero. -/
def D3extend (t : ℝ) : ℝ :=
    (!![Sextend t,iteratedDeriv 1 Sextend t,iteratedDeriv 2 Sextend t;
         iteratedDeriv 1 Sextend t,iteratedDeriv 2 Sextend t,iteratedDeriv 3 Sextend t;
         iteratedDeriv 2 Sextend t,iteratedDeriv 3 Sextend t,iteratedDeriv 4 Sextend t] : Matrix (Fin 3) (Fin 3) ℝ).det

def Fextend (t : ℝ) : ℝ :=
    (iteratedDeriv 1 Sextend t)^2-Sextend t*iteratedDeriv 2 Sextend t

/-- Equation (5) including its analytic endpoint t=0. -/
theorem determinant_negative_extended (t : ℝ) (ht : 0≤t) : D3extend t<0 := by
  sorry

/-- Positivity for the same analytic extension, including its endpoint. -/
theorem turan_positive_extended (t : ℝ) (ht : 0≤t) : 0<Fextend t := by
  sorry


end
end ThetaConcavityRegistration
