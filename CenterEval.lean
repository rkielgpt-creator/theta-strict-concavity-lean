module

public import CoefficientTable

@[expose] public section
namespace ThetaConcavity.CompactProof
open Finset Real ThetaConcavity.Coefficients ThetaConcavity.Compact ThetaConcavity.Interval
noncomputable section

theorem pow_diff_bound {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (k : ℕ) :
    b^k-a^k≤(b-a)*(k:ℝ)*c^(k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : 0≤b := ha.trans hab
    have hc : 0≤c := hb.trans hbc
    cases k with
    | zero => simp
    | succ k =>
      have h1 := mul_le_mul_of_nonneg_right ih hb
      have he : b^(k+2)-a^(k+2) = (b^(k+1)-a^(k+1))*b+a^(k+1)*(b-a) := by
        rw [show k+2=(k+1)+1 by omega,pow_succ b,pow_succ a]
        ring
      have h3 : (b^(k+1)-a^(k+1))*b ≤ ((b-a)*((k+1:ℕ):ℝ)*c^k)*c := by
        have hh : (b^(k+1)-a^(k+1))*b ≤ ((b-a)*((k+1:ℕ):ℝ)*c^k)*b := by
          simpa using h1
        exact hh.trans (mul_le_mul_of_nonneg_left hbc (by positivity [sub_nonneg.mpr hab]))
      have h4 : a^(k+1)*(b-a) ≤ c^(k+1)*(b-a) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (hab.trans hbc) _) (sub_nonneg.mpr hab)
      change b^(k+2)-a^(k+2) ≤ (b-a)*((k+2:ℕ):ℝ)*c^(k+2-1)
      rw [he,show k+2-1=k+1 by omega]
      have h := add_le_add h3 h4
      convert h using 1 <;> push_cast <;> rw [pow_succ c] <;> ring

def evalCenterQ (L : List ℤ) (q : ℚ) : ℚ :=
  ((List.range L.length).map (fun (j : ℕ) => ((L[j]?.getD 0:ℤ):ℚ)*q^j)).sum

def evalLipschitzQ (L : List ℤ) (q : ℚ) : ℚ :=
  ((List.range L.length).map (fun (j : ℕ) => |(((L[j]?.getD 0:ℤ):ℚ))| *(j:ℚ)*q^(j-1))).sum

theorem sum_range_list_rat (f : ℕ→ℚ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem evalCenter_cast (L : List ℤ) (q : ℚ) :
    (evalCenterQ L q:ℝ)=evalList (q:ℝ) L := by
  rw [evalCenterQ,sum_range_list_rat,evalList_sum]
  push_cast
  rfl

theorem eval_lipschitz (L : List ℤ) {a b : ℚ} {q : ℝ}
    (ha : (0:ℝ)≤a) (hab : (a:ℝ)≤q) (hqb : q≤b) :
    |evalList q L-evalList (a:ℝ) L| ≤ (b-a:ℚ)*(evalLipschitzQ L b:ℝ) := by
  rw [evalList_sum,evalList_sum,← sum_sub_distrib,evalLipschitzQ,sum_range_list_rat]
  push_cast
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range L.length, |((L[j]?.getD 0:ℤ):ℝ)*q^j - ((L[j]?.getD 0:ℤ):ℝ)*(a:ℝ)^j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))]
      have hh := pow_diff_bound ha hab hqb j
      have hh' : q^j-(a:ℝ)^j ≤ ((b:ℝ)-a)*(j:ℝ)*(b:ℝ)^(j-1) := hh.trans (by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hqb _) (Nat.cast_nonneg _)) (by positivity [ha.trans (hab.trans hqb)]))
      have ht := mul_le_mul_of_nonneg_left hh' (abs_nonneg (((L[j]?.getD 0:ℤ):ℝ)))
      convert ht using 1 <;> ring

def centerBracket (L : List ℤ) (z : QI) : QI :=
  let v := evalCenterQ L z.lo
  let e := (z.hi-z.lo)*evalLipschitzQ L z.hi
  ⟨v-e,v+e⟩

theorem centerBracket_sound (L : List ℤ) {z : QI} {q : ℝ}
    (hq : Mem q z.toReal) (hpos : 0≤z.lo) : Mem (evalList q L) (centerBracket L z).toReal := by
  have h := eval_lipschitz L (by exact_mod_cast hpos) hq.1 hq.2
  have hh := abs_le.mp h
  simp only [centerBracket,QI.toReal,Mem,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,evalCenter_cast] at *
  push_cast at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

end
end ThetaConcavity.CompactProof
