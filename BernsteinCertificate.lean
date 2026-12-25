module

public import IntervalCertificate
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace ThetaConcavity.Interval
open Finset
noncomputable section

def bernsteinCoeff (n : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), c j * (k.choose j:ℝ)/(n.choose j:ℝ)

theorem bernstein_monomial {n j : ℕ} (hj : j ≤ n) (x : ℝ) :
    (∑ k ∈ range (n+1), (k.choose j:ℝ)/(n.choose j:ℝ) * bernsteinWeight n k x) = x^j := by
  let f := fun k : ℕ => (k.choose j:ℝ)/(n.choose j:ℝ) * bernsteinWeight n k x
  have hzero : ∑ k ∈ range j, f k = 0 := by
    apply sum_eq_zero
    intro k hk
    have hkj : k < j := mem_range.mp hk
    simp [f,Nat.choose_eq_zero_of_lt hkj]
  change (∑ k ∈ range (n+1), f k) = _
  rw [← sum_range_add_sum_Ico f (by omega : j ≤ n+1), hzero, zero_add,
    sum_Ico_eq_sum_range]
  have hn : n+1-j = n-j+1 := by omega
  rw [hn]
  have hchoose : (n.choose j:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  calc
    _ = ∑ k ∈ range (n-j+1), x^j * bernsteinWeight (n-j) k x := by
      apply sum_congr rfl
      intro k hk
      have hkj : k+j ≤ n := by have := mem_range.mp hk; omega
      have hc : (n.choose (j+k):ℝ) * ((j+k).choose j:ℝ) =
          (n.choose j:ℝ) * ((n-j).choose k:ℝ) := by
        have hh := Nat.choose_mul (s := j) (k := j+k) (n := n) (by omega)
        rw [show j+k-j=k by omega] at hh
        exact_mod_cast hh
      have hc' : (n.choose (j+k):ℝ) * ((j+k).choose j:ℝ) / (n.choose j:ℝ) =
          ((n-j).choose k:ℝ) := by rw [hc]; field_simp
      have hx : n - (j+k) = n-j-k := by omega
      dsimp [f,bernsteinWeight]
      rw [hx, pow_add]
      calc
        _ = ((n.choose (j+k):ℝ)*((j+k).choose j:ℝ)/(n.choose j:ℝ)) *
              (x^j*x^k*(1-x)^(n-j-k)) := by ring
        _ = _ := by rw [hc']; ring
    _ = _ := by rw [← mul_sum, bernstein_partition, mul_one]

theorem bernstein_expansion (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ range (n+1), bernsteinCoeff n c k * bernsteinWeight n k x =
      ∑ j ∈ range (n+1), c j*x^j := by
  unfold bernsteinCoeff
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by have := mem_range.mp hj; omega
  calc
    _ = c j * ∑ k ∈ range (n+1), (k.choose j:ℝ)/(n.choose j:ℝ)*bernsteinWeight n k x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [bernstein_monomial hjn]

theorem bernstein_polynomial_upper (n : ℕ) (c : ℕ → ℝ) (M x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hcoeff : ∀ k ∈ range (n+1), bernsteinCoeff n c k ≤ M) :
    ∑ j ∈ range (n+1), c j*x^j ≤ M := by
  rw [← bernstein_expansion]
  exact bernstein_upper n (bernsteinCoeff n c) M x hx hx1 hcoeff

end
end ThetaConcavity.Interval
