module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section
namespace ThetaConcavity.Ray
open Real
noncomputable section

theorem q_bounds {r : ℝ} (hr : 1/4 ≤ r) :
    (17/2:ℝ) ≤ π*exp (4*r) ∧ 34*r ≤ π*exp (4*r) := by
  have he : (2.71:ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hp : (3.14:ℝ) ≤ π := Real.pi_gt_d2.le
  have h1 : (8.5:ℝ) ≤ π*exp 1 := calc
    _ ≤ (3.14:ℝ)*2.71 := by norm_num
    _ ≤ _ := mul_le_mul hp he.le (by norm_num) (by positivity)
  constructor
  · calc
      _ ≤ π*exp 1 := by convert h1 using 1 <;> norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · have hb : 4*r ≤ exp (4*r-1) := by linarith [Real.add_one_le_exp (4*r-1)]
    calc
      34*r = (8.5:ℝ)*(4*r) := by ring
      _ ≤ (π*exp 1)*(4*r) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ (π*exp 1)*exp (4*r-1) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem exp_q0_bound : (2:ℝ)^12 ≤ exp (17/2) := by
  have h : (2.71:ℝ) ≤ exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have h' : (1.5:ℝ) ≤ exp (1/2) := by linarith [Real.add_one_le_exp (1/2)]
  calc
    _ ≤ (2.71:ℝ)^8*1.5 := by norm_num
    _ ≤ exp 1 ^ 8 * exp (1/2) := mul_le_mul (pow_le_pow_left₀ (by norm_num) h _) h' (by norm_num) (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num

theorem ray_scaled_decay {q : ℝ} (hq : 17/2 ≤ q) :
    (q/(17/2))^15 * exp (-3*(q-17/2)) ≤ 1 := by
  have h1 : q/(17/2) ≤ exp ((q-17/2)/(17/2)) := by
    linarith [Real.add_one_le_exp ((q-17/2)/(17/2))]
  have h2 : (q/(17/2))^15 ≤ exp (3*(q-17/2)) := calc
    _ ≤ exp ((q-17/2)/(17/2))^15 := pow_le_pow_left₀ (by positivity) h1 _
    _ = exp ((15:ℝ)*((q-17/2)/(17/2))) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ exp (3*(q-17/2))*exp (-3*(q-17/2)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 1 := by rw [← Real.exp_add, show 3*(q-17/2)+ -3*(q-17/2)=0 by ring, Real.exp_zero]

/-- Uniform geometric majorant for each omitted mode at the endpoint. -/
theorem mode_geometric (j n : ℕ) :
    ((n+2:ℕ):ℝ)^(2+2*j) / ((2:ℝ)^12)^((n+2)^2-1) ≤
      (2:ℝ)^(2+2*j)/2^36 * (((3/2:ℝ)^(2+2*j))/2^60)^n := by
  have hm : ∀ n : ℕ, ((n+2:ℕ):ℝ) ≤ 2*(3/2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hn : (2:ℝ) ≤ ((n+2:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      calc
        _ = ((n+2:ℕ):ℝ)+1 := by push_cast; ring
        _ ≤ (3/2:ℝ)*((n+2:ℕ):ℝ) := by linarith
        _ ≤ (3/2:ℝ)*(2*(3/2:ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hn : 3+5*n ≤ (n+2)^2-1 := by
    have hs : n ≤ n*n := Nat.le_mul_self n
    have hpow : (n+2)^2 = n*n+4*n+4 := by ring
    omega
  have hden : (2:ℝ)^(12*(3+5*n)) ≤ (2:ℝ)^(12*((n+2)^2-1)) := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 12 hn)
  rw [← pow_mul]
  calc
    _ ≤ (2*(3/2:ℝ)^n)^(2+2*j)/(2:ℝ)^(12*(3+5*n)) := by
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) (hm n) _) (by positivity) hden
    _ = _ := by
      have hp : ((3/2:ℝ)^n)^(2+2*j) = ((3/2:ℝ)^(2+2*j))^n := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hd : (2:ℝ)^(12*(3+5*n)) = 2^36*(2^60)^n := by
        rw [show (12*(3+5*n):ℕ) = 36+60*n by ring, pow_add, pow_mul]
      rw [mul_pow, hp, hd]
      rw [show (((3/2:ℝ)^(2+2*j))/2^60)^n =
        (((3/2:ℝ)^(2+2*j))^n)/((2:ℝ)^60)^n by exact div_pow ..]
      exact (div_mul_div_comm _ _ _ _).symm

def geoRatio (j : ℕ) : ℝ := (3/2:ℝ)^(2+2*j)/2^60

theorem geoRatio_nonneg (j : ℕ) : 0 ≤ geoRatio j := by unfold geoRatio; positivity

theorem geoRatio_lt_one {j : ℕ} (hj : j ≤ 5) : geoRatio j < 1 := by
  interval_cases j <;> norm_num [geoRatio]

def endpointTerm (j n : ℕ) : ℝ :=
    ((n+2:ℕ):ℝ)^(2+2*j) / ((2:ℝ)^12)^((n+2)^2-1)

theorem endpointTerm_nonneg (j n : ℕ) : 0 ≤ endpointTerm j n := by
  unfold endpointTerm
  positivity

theorem endpoint_summable {j : ℕ} (hj : j ≤ 5) : Summable (endpointTerm j) := by
  have hs := summable_geometric_of_lt_one (geoRatio_nonneg j) (geoRatio_lt_one hj)
  apply Summable.of_nonneg_of_le (endpointTerm_nonneg j)
    (fun n => mode_geometric j n)
    (hs.mul_left ((2:ℝ)^(2+2*j)/2^36))

theorem endpoint_bound {j : ℕ} (hj : j ≤ 5) :
    (∑' n : ℕ, endpointTerm j n) ≤ (2:ℝ)^(2+2*j)/2^36/(1-geoRatio j) := by
  have hs := summable_geometric_of_lt_one (geoRatio_nonneg j) (geoRatio_lt_one hj)
  calc
    _ ≤ ∑' n : ℕ, ((2:ℝ)^(2+2*j)/2^36)*(geoRatio j)^n :=
      (endpoint_summable hj).tsum_le_tsum (fun n => mode_geometric j n) (hs.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (geoRatio_nonneg _) (geoRatio_lt_one hj)]; ring

theorem monomial_bound (i j D : ℕ) (c r q m : ℝ)
    (hr : 0 ≤ r) (hq : 17/2 ≤ q) (hrq : 34*r ≤ q) (hm : 0 ≤ m)
    (hdeg : i+j ≤ D) :
    |c*r^i*(m^2*q)^j| ≤
      (|c| *(1/4:ℝ)^i*(17/2:ℝ)^j*m^(2*j))*(q/(17/2))^D := by
  let z := q/(17/2)
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hr' : r ≤ (1/4:ℝ)*z := by dsimp [z]; linarith
  have hq' : m^2*q = ((17/2:ℝ)*m^2)*z := by dsimp [z]; ring
  have hq0 : 0 ≤ q := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr i),
    abs_of_nonneg (pow_nonneg (mul_nonneg (sq_nonneg m) hq0) j), hq']
  calc
    _ ≤ |c| *((1/4:ℝ)*z)^i*(((17/2:ℝ)*m^2)*z)^j := by
      gcongr
    _ = (|c| *(1/4:ℝ)^i*(17/2:ℝ)^j*m^(2*j))*z^(i+j) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hdeg) (by positivity)

theorem mode_exp_bound (n : ℕ) {q : ℝ} (hq : 17/2 ≤ q) :
    exp (-((((n+2:ℕ):ℝ)^2-1)*q)) ≤
      exp (-3*(q-17/2))/((2:ℝ)^12)^((n+2)^2-1) := by
  let k : ℕ := (n+2)^2-1
  have hk : 3 ≤ k := by
    dsimp [k]
    have h : (4:ℕ) ≤ (n+2)^2 := by
      exact Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
    omega
  have hkc : (k:ℝ) = ((n+2:ℕ):ℝ)^2-1 := by
    dsimp [k]
    rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by omega))]
    push_cast
    ring
  rw [← hkc]
  change exp (-((k:ℝ)*q)) ≤ exp (-3*(q-17/2))/((2:ℝ)^12)^k
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have he : exp (-((k:ℝ)*q)) ≤ exp (-3*(q-17/2)-k*(17/2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hq)]
  calc
    _ ≤ _ := he
    _ = exp (-3*(q-17/2))/(exp (17/2))^k := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_nat_mul]
      ring
    _ ≤ _ := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) exp_q0_bound _)

/-- Coefficients of a polynomial in r and Q, with their two exponents. -/
abbrev Coeff := ℤ × ℕ × ℕ

def coeffEval (r Q : ℝ) (a : Coeff) : ℝ := (a.1:ℝ)*r^a.2.1*Q^a.2.2

def coeffBound (a : Coeff) : ℝ := |(a.1:ℝ)| *(1/4:ℝ)^a.2.1*(17/2:ℝ)^a.2.2

def polyEval (L : List Coeff) (r Q : ℝ) : ℝ := (L.map (coeffEval r Q)).sum

def polyMajor (L : List Coeff) (m : ℝ) : ℝ :=
  (L.map (fun a => coeffBound a * m^(2*a.2.2))).sum

theorem polyMajor_nonneg (L : List Coeff) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ polyMajor L m := by
  induction L with
  | nil => simp [polyMajor]
  | cons a L ih =>
    simp only [polyMajor, List.map_cons, List.sum_cons] at *
    exact add_nonneg (by unfold coeffBound; positivity) ih

theorem poly_bound (L : List Coeff) (D : ℕ) {r q m : ℝ}
    (hr : 0 ≤ r) (hq : 17/2 ≤ q) (hrq : 34*r ≤ q) (hm : 0 ≤ m)
    (hdeg : ∀ a ∈ L, a.2.1+a.2.2 ≤ D) :
    |polyEval L r (m^2*q)| ≤ polyMajor L m * (q/(17/2))^D := by
  induction L with
  | nil => simp [polyEval,polyMajor]
  | cons a L ih =>
    have hd : a.2.1+a.2.2 ≤ D := hdeg a (by simp)
    have ht : ∀ a' ∈ L, a'.2.1+a'.2.2 ≤ D := by
      intro a' ha'
      exact hdeg a' (List.mem_cons_of_mem _ ha')
    have ha := monomial_bound a.2.1 a.2.2 D (a.1:ℝ) r q m hr hq hrq hm hd
    simp only [polyEval, polyMajor, List.map_cons,List.sum_cons]
    calc
      _ ≤ |coeffEval r (m^2*q) a| + |(List.map (coeffEval r (m^2*q)) L).sum| := abs_add_le ..
      _ ≤ coeffBound a*m^(2*a.2.2)*(q/(17/2))^D + polyMajor L m*(q/(17/2))^D := by
        exact add_le_add ha (ih ht)
      _ = _ := by rw [add_mul]; rfl

def tailMajor (L : List Coeff) (n : ℕ) : ℝ :=
  (L.map (fun a => coeffBound a * endpointTerm a.2.2 n)).sum

def tailConst (L : List Coeff) : ℝ :=
  (L.map (fun a => coeffBound a * ((2:ℝ)^(2+2*a.2.2)/2^36/(1-geoRatio a.2.2)))).sum

theorem coeffBound_nonneg (a : Coeff) : 0 ≤ coeffBound a := by unfold coeffBound; positivity

theorem tailMajor_summable (L : List Coeff) (hj : ∀ a ∈ L, a.2.2 ≤ 5) :
    Summable (tailMajor L) := by
  induction L with
  | nil =>
    change Summable (fun _ : ℕ => (0:ℝ))
    exact summable_zero
  | cons a L ih =>
    have ha := endpoint_summable (hj a (by simp))
    have hL := ih (fun a' ha' => hj a' (List.mem_cons_of_mem _ ha'))
    exact (ha.mul_left (coeffBound a)).add hL

theorem tailMajor_tsum_bound (L : List Coeff) (hj : ∀ a ∈ L, a.2.2 ≤ 5) :
    (∑' n : ℕ, tailMajor L n) ≤ tailConst L := by
  induction L with
  | nil => simp [tailMajor,tailConst]
  | cons a L ih =>
    have ha := endpoint_summable (hj a (by simp))
    have hL : ∀ a' ∈ L, a'.2.2 ≤ 5 := fun a' ha' => hj a' (List.mem_cons_of_mem _ ha')
    have hs := tailMajor_summable L hL
    change (∑' n : ℕ, (coeffBound a*endpointTerm a.2.2 n+tailMajor L n)) ≤ _
    rw [(ha.mul_left _).tsum_add hs, tsum_mul_left]
    exact add_le_add (mul_le_mul_of_nonneg_left (endpoint_bound (hj a (by simp))) (coeffBound_nonneg a)) (ih hL)

theorem tailMajor_factor (L : List Coeff) (n : ℕ) :
    tailMajor L n = polyMajor L ((n+2:ℕ):ℝ) * ((n+2:ℕ):ℝ)^2 /
      ((2:ℝ)^12)^((n+2)^2-1) := by
  induction L with
  | nil => simp [tailMajor,polyMajor]
  | cons a L ih =>
    change coeffBound a * endpointTerm a.2.2 n + tailMajor L n = _
    rw [ih]
    simp only [polyMajor,List.map_cons,List.sum_cons,endpointTerm]
    rw [pow_add]
    ring

theorem tailMajor_nonneg (L : List Coeff) (n : ℕ) : 0 ≤ tailMajor L n := by
  rw [tailMajor_factor]
  positivity [polyMajor_nonneg L (by positivity : 0 ≤ ((n+2:ℕ):ℝ))]

theorem polynomial_tail_term_bound (L : List Coeff) (D n : ℕ) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 17/2 ≤ q) (hrq : 34*r ≤ q)
    (hdeg : ∀ a ∈ L, a.2.1+a.2.2 ≤ D) :
    |((n+2:ℕ):ℝ)^2 * exp (-((((n+2:ℕ):ℝ)^2-1)*q)) *
        polyEval L r (((n+2:ℕ):ℝ)^2*q)| ≤
      tailMajor L n * (q/(17/2))^D * exp (-3*(q-17/2)) := by
  let m : ℝ := ((n+2:ℕ):ℝ)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hp := poly_bound L D hr hq hrq hm hdeg
  have he := mode_exp_bound n hq
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg m), abs_of_nonneg (Real.exp_pos _).le]
  change m^2*exp (-((m^2-1)*q))* |polyEval L r (m^2*q)| ≤ _
  calc
    _ ≤ m^2*(exp (-3*(q-17/2))/((2:ℝ)^12)^((n+2)^2-1))*
          (polyMajor L m * (q/(17/2))^D) := by
      gcongr
    _ = _ := by rw [tailMajor_factor]; dsimp [m]; ring

end
end ThetaConcavity.Ray
