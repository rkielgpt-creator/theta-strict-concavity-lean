module
public import MomentKernelAlgebra
@[expose] public section
namespace ThetaConcavity
open Real Matrix
noncomputable section

def momentWeight (n : ℕ) : ℝ := (n.factorial:ℝ)/((2*n).factorial:ℝ)

theorem momentWeight_pos (n : ℕ) : 0 < momentWeight n := by
  unfold momentWeight
  positivity

theorem momentWeight_succ (n : ℕ) :
    momentWeight (n+1)=momentWeight n/(2*(2*(n:ℝ)+1)) := by
  unfold momentWeight
  rw [show 2*(n+1)=2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n+1),
    Nat.factorial_succ (2*n)]
  push_cast
  field_simp [Nat.factorial_ne_zero] <;> ring

def momentGamma (f : ℕ→ℝ) (n : ℕ) := momentWeight n*f n

def momentHankel (f : ℕ→ℝ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![momentGamma f n,momentGamma f (n+1),momentGamma f (n+2);
     momentGamma f (n+1),momentGamma f (n+2),momentGamma f (n+3);
     momentGamma f (n+2),momentGamma f (n+3),momentGamma f (n+4)]

def momentIBPMatrix (f : ℕ→ℝ) (n : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2*(n:ℝ)+3)*(2*(n:ℝ)+1)*f n,(2*(n:ℝ)+3)*f (n+1),f (n+2);
     (2*(n:ℝ)+5)*(2*(n:ℝ)+3)*f (n+1),(2*(n:ℝ)+5)*f (n+2),f (n+3);
     (2*(n:ℝ)+7)*(2*(n:ℝ)+5)*f (n+2),(2*(n:ℝ)+7)*f (n+3),f (n+4)]

theorem moment_det_normalization (f : ℕ→ℝ) (n : ℕ) :
    (momentHankel f n).det =
      momentWeight (n+2)^3/((2*(n:ℝ)+5)^2*(2*(n:ℝ)+7))*(momentIBPMatrix f n).det := by
  have w1 := momentWeight_succ n
  have w2 := momentWeight_succ (n+1)
  have w3 := momentWeight_succ (n+2)
  have w4 := momentWeight_succ (n+3)
  have w0 : momentWeight n = momentWeight (n+2)*(2*(2*(n:ℝ)+1))*(2*(2*(n:ℝ)+3)) := by
    push_cast at w2
    have h1 : momentWeight n=momentWeight (n+1)*(2*(2*(n:ℝ)+1)) := by
      exact (eq_div_iff (by positivity)).mp w1 |>.symm
    have h2 : momentWeight (n+1)=momentWeight (n+2)*(2*(2*(n:ℝ)+3)) := by
      have hh : momentWeight (n+2)=momentWeight (n+1)/(2*(2*(n:ℝ)+3)) := by convert w2 using 1 <;> ring
      exact ((eq_div_iff (show 2*(2*(n:ℝ)+3)≠0 by positivity)).mp hh).symm
    rw [h1,h2]; ring
  have w1' : momentWeight (n+1)=momentWeight (n+2)*(2*(2*(n:ℝ)+3)) := by
    push_cast at w2
    have h : momentWeight (n+2)=momentWeight (n+1)/(2*(2*(n:ℝ)+3)) := by convert w2 using 1 <;> ring
    exact ((eq_div_iff (by positivity)).mp h).symm
  have w3' : momentWeight (n+3)=momentWeight (n+2)/(2*(2*(n:ℝ)+5)) := by
    push_cast at w3
    convert w3 using 1 <;> ring
  have w4' : momentWeight (n+4)=momentWeight (n+2)/(2*(2*(n:ℝ)+5))/(2*(2*(n:ℝ)+7)) := by
    have h : momentWeight (n+4)=momentWeight (n+3)/(2*(2*(n:ℝ)+7)) := by
      push_cast at w4
      convert w4 using 1 <;> ring
    rw [h,w3']
  simp [momentHankel,momentIBPMatrix,Matrix.det_fin_three,momentGamma,w0,w1',w3',w4']
  field_simp <;> ring

end
end ThetaConcavity
