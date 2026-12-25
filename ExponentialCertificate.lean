module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

@[expose] public section
namespace ThetaConcavity.Enclosure
open Real Finset
noncomputable section

def expPartial (x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, x^k/k.factorial

def expError (x : ℝ) (n : ℕ) : ℝ := x^n*((n+1:ℕ):ℝ)/(n.factorial*n)

theorem exp_bracket {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hn : 0 < n) :
    expPartial x n ≤ exp x ∧ exp x ≤ expPartial x n+expError x n := by
  exact ⟨Real.sum_le_exp_of_nonneg hx n, by
    simpa [expPartial,expError] using Real.exp_bound' hx h1 hn⟩

theorem exp_scaling_bracket {x : ℝ} {m n : ℕ} (hx : 0 ≤ x) (hm : 0 < m)
    (hx1 : x ≤ m) (hn : 0 < n) :
    (expPartial (x/m) n)^m ≤ exp x ∧
      exp x ≤ (expPartial (x/m) n+expError (x/m) n)^m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hy : 0 ≤ x/m := div_nonneg hx hm0.le
  have hy1 : x/m ≤ 1 := (div_le_iff₀ hm0).2 (by simpa using hx1)
  have hb := exp_bracket hy hy1 hn
  have hp : 0 ≤ expPartial (x/m) n := by
    unfold expPartial
    exact sum_nonneg (fun _ _ => by positivity)
  have hpow : exp x = (exp (x/m))^m := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hm0]
  rw [hpow]
  exact ⟨pow_le_pow_left₀ hp hb.1 _, pow_le_pow_left₀ (by positivity) hb.2 _⟩

theorem pi_bracket : (3.14159265358979323846:ℝ) ≤ π ∧ π ≤ 3.14159265358979323847 :=
  ⟨Real.pi_gt_d20.le,Real.pi_lt_d20.le⟩

end
end ThetaConcavity.Enclosure
