module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

namespace ThetaConcavity.Interval
noncomputable section

structure I where
  lo : ℝ
  hi : ℝ

def Mem (x : ℝ) (a : I) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def mul (a b : I) : I :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def pt (x : ℝ) : I := ⟨x,x⟩

theorem pt_mem (x : ℝ) : Mem x (pt x) := ⟨le_rfl,le_rfl⟩
theorem add_sound {a b : I} {x y : ℝ} (hx : Mem x a) (hy : Mem y b) : Mem (x+y) (add a b) :=
  ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem neg_sound {a : I} {x : ℝ} (hx : Mem x a) : Mem (-x) (neg a) :=
  ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem mul_sound {a b : I} {x y : ℝ} (hx : Mem x a) (hy : Mem y b) : Mem (x*y) (mul a b) := by
  constructor
  · change min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) ≤ x*y
    by_cases h : 0 ≤ y
    · have h1 := mul_le_mul_of_nonneg_right hx.1 h
      apply le_trans _ h1
      by_cases h2 : 0 ≤ a.lo
      · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h2))
      · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge h2)))
    · have h1 := mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge h)
      apply le_trans _ h1
      by_cases h2 : 0 ≤ a.hi
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h2))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge h2)))
  · change x*y ≤ max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
    by_cases h : 0 ≤ y
    · have h1 := mul_le_mul_of_nonneg_right hx.2 h
      apply le_trans h1
      by_cases h2 : 0 ≤ a.hi
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge h2)) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h1 := mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge h)
      apply le_trans h1
      by_cases h2 : 0 ≤ a.lo
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge h2)) (le_trans (le_max_left _ _) (le_max_left _ _))

def isum {α : Type} (s : Finset α) (f : α → I) : I := ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

theorem sum_sound {α : Type} {s : Finset α} {f : α → I} {x : α → ℝ}
    (h : ∀ i ∈ s, Mem (x i) (f i)) : Mem (∑ i ∈ s, x i) (isum s f) :=
  ⟨Finset.sum_le_sum (fun i hi => (h i hi).1), Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

-- Determinant error by three-factor telescoping, as used on the ray, transition band and compact region.
theorem triple_error (a b c a' b' c' A B C ea eb ec : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
    (ha' : |a'| ≤ A) (hb' : |b'| ≤ B) (hc' : |c'| ≤ C)
    (hea : |a-a'| ≤ ea) (heb : |b-b'| ≤ eb) (hec : |c-c'| ≤ ec) :
    |a*b*c-a'*b'*c'| ≤ ea*B*C+A*eb*C+A*B*ec := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  have hea0 : 0 ≤ ea := (abs_nonneg _).trans hea
  have heb0 : 0 ≤ eb := (abs_nonneg _).trans heb
  have hec0 : 0 ≤ ec := (abs_nonneg _).trans hec
  rw [show a*b*c-a'*b'*c' = ((a-a')*b*c+a'*(b-b')*c)+a'*b'*(c-c') by ring]
  calc
    _ ≤ |(a-a')*b*c+a'*(b-b')*c|+|a'*b'*(c-c')| := abs_add_le _ _
    _ ≤ (|(a-a')*b*c|+|a'*(b-b')*c|)+|a'*b'*(c-c')| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (ea*B*C+A*eb*C)+A*B*ec := by
      simp only [abs_mul]
      gcongr


def bernsteinWeight (n k : ℕ) (x : ℝ) : ℝ := (Nat.choose n k:ℝ)*x^k*(1-x)^(n-k)

theorem bernsteinWeight_nonneg (n k : ℕ) {x : ℝ} (hx : 0≤x) (h1 : x≤1) :
    0 ≤ bernsteinWeight n k x := by
  have hy : 0 ≤ 1-x := by linarith
  unfold bernsteinWeight
  positivity

theorem bernstein_partition (n : ℕ) (x : ℝ) : ∑ k ∈ Finset.range (n+1), bernsteinWeight n k x = 1 := by
  have h := add_pow x (1-x) n
  rw [show x+(1-x)=1 by ring,one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  unfold bernsteinWeight
  ring

theorem bernstein_upper (n : ℕ) (b : ℕ → ℝ) (M x : ℝ) (hx : 0≤x) (h1 : x≤1)
    (hb : ∀ k ∈ Finset.range (n+1), b k ≤ M) :
    ∑ k ∈ Finset.range (n+1), b k * bernsteinWeight n k x ≤ M := by
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), M*bernsteinWeight n k x := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_right (hb k hk) (bernsteinWeight_nonneg n k hx h1)
    _ = M := by rw [← Finset.mul_sum,bernstein_partition,mul_one]

end
end ThetaConcavity.Interval
