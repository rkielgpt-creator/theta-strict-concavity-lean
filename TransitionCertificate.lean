module

public import RayApplication
public import ThetaCoefficient

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Coefficients
noncomputable section

theorem exp_quadratic {x : ℝ} (hx : 0≤x) : 1+4*x+8*x^2 ≤ exp (4*x) := by
  have h := Real.sum_le_exp_of_nonneg (show 0≤4*x by positivity) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  nlinarith

theorem curve_envelope {ra X Qa qa zmax x : ℝ}
    (hQa : 0≤Qa) (hqa : Qa≤qa) (hl : Qa≤Real.pi*exp (4*ra))
    (hu : Real.pi*exp (4*ra)≤qa) (hx : 0≤x) (hxX : x≤X)
    (hZ : qa*exp (4*X)-Qa*(1+4*X+8*X^2)≤zmax) :
    0≤Real.pi*exp (4*(ra+x))-Qa*(1+4*x+8*x^2) ∧
      Real.pi*exp (4*(ra+x))-Qa*(1+4*x+8*x^2)≤zmax := by
  have hX : 0≤X := hx.trans hxX
  have hqa0 : 0≤qa := hQa.trans hqa
  have hd : 0≤X-x := sub_nonneg.mpr hxX
  have heq : Real.pi*exp (4*(ra+x)) =
    (Real.pi*exp (4*ra))*exp (4*x) := by rw [show 4*(ra+x)=4*ra+4*x by ring,exp_add];ring
  rw [heq]
  constructor
  · have he := exp_quadratic hx
    have h1 := mul_le_mul_of_nonneg_left he hQa
    have h2 := mul_le_mul_of_nonneg_right hl (exp_nonneg (4*x))
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hu (exp_nonneg (4*x))
    have h2 : qa*exp (4*x)-Qa*(1+4*x+8*x^2) ≤
        qa*exp (4*X)-Qa*(1+4*X+8*X^2) := by
      have hd1 := exp_quadratic hd
      have hx1 : 1+4*x ≤ exp (4*x) := by linarith [Real.add_one_le_exp (4*x)]
      have hx2 : qa*(1+4*x) ≤ qa*exp (4*x) :=
        mul_le_mul_of_nonneg_left hx1 (hQa.trans hqa)
      have he1 : qa*exp (4*x)*(4*(X-x)+8*(X-x)^2) ≤
          qa*exp (4*x)*(exp (4*(X-x))-1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have he2 : Qa*(1+4*x)*(4*(X-x)+8*(X-x)^2) ≤
          qa*exp (4*x)*(4*(X-x)+8*(X-x)^2) := by
        have hh := mul_le_mul_of_nonneg_right hqa (by positivity : 0≤1+4*x)
        exact mul_le_mul_of_nonneg_right (hh.trans hx2) (by positivity)
      have he3 : qa*exp (4*x)*(exp (4*(X-x))-1)=qa*exp (4*X)-qa*exp (4*x) := by
        rw [mul_sub,mul_one,mul_assoc,← exp_add,show 4*x+4*(X-x)=4*X by ring]
      rw [he3] at he1
      have hpoly : Qa*(1+4*X+8*X^2)-Qa*(1+4*x+8*x^2) ≤
          Qa*(1+4*x)*(4*(X-x)+8*(X-x)^2) := by
        have hh : 0≤Qa*4*x*(8*(X-x)^2) := by positivity
        nlinarith
      linarith [he2.trans he1,hpoly]
    linarith

abbrev RatCoeff := ℚ × ℕ × ℕ

def termEval (x z : ℝ) (c : RatCoeff) : ℝ := (c.1:ℝ)*x^c.2.1*z^c.2.2

def polyEval (L : List RatCoeff) (x z : ℝ) : ℝ := (L.map (termEval x z)).sum

def cornerTerm (X Z : ℚ) (c : RatCoeff) : ℚ :=
  if c.2.1=0 ∧ c.2.2=0 then c.1 else max 0 (c.1*X^c.2.1*Z^c.2.2)

def cornerUpper (L : List RatCoeff) (X Z : ℚ) : ℚ := (L.map (cornerTerm X Z)).sum

theorem cornerTerm_upper (c : RatCoeff) {x z : ℝ} {X Z : ℚ}
    (hx : 0≤x) (hz : 0≤z) (hxX : x≤X) (hzZ : z≤Z) :
    termEval x z c ≤ (cornerTerm X Z c:ℝ) := by
  unfold termEval cornerTerm
  split_ifs with h
  · rw [h.1,h.2]; simp
  · push_cast
    by_cases hc : 0≤(c.1:ℝ)
    · have hX : (0:ℝ)≤X := hx.trans hxX
      have hZ : (0:ℝ)≤Z := hz.trans hzZ
      apply le_trans _ (le_max_right _ _)
      gcongr
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hc) (by positivity)) (by positivity)).trans (le_max_left _ _)

theorem poly_corner_upper (L : List RatCoeff) {x z : ℝ} {X Z : ℚ}
    (hx : 0≤x) (hz : 0≤z) (hxX : x≤X) (hzZ : z≤Z) :
    polyEval L x z ≤ (cornerUpper L X Z:ℝ) := by
  induction L with
  | nil => simp [polyEval,cornerUpper]
  | cons a as ih =>
    change termEval x z a + polyEval as x z ≤ (cornerTerm X Z a + cornerUpper as X Z:ℚ)
    push_cast
    exact add_le_add (cornerTerm_upper a hx hz hxX hzZ) ih

def cornerTermLo (X Z : ℚ) (c : RatCoeff) : ℚ :=
  if c.2.1=0 ∧ c.2.2=0 then c.1 else min 0 (c.1*X^c.2.1*Z^c.2.2)

def cornerLower (L : List RatCoeff) (X Z : ℚ) : ℚ := (L.map (cornerTermLo X Z)).sum

theorem cornerTerm_lower (c : RatCoeff) {x z : ℝ} {X Z : ℚ}
    (hx : 0≤x) (hz : 0≤z) (hxX : x≤X) (hzZ : z≤Z) :
    (cornerTermLo X Z c:ℝ) ≤ termEval x z c := by
  unfold termEval cornerTermLo
  split_ifs with h
  · rw [h.1,h.2]; simp
  · push_cast
    by_cases hc : (c.1:ℝ)≤0
    · apply le_trans (min_le_right _ _) _
      have h1 : x^c.2.1*z^c.2.2 ≤ (X:ℝ)^c.2.1*(Z:ℝ)^c.2.2 := by
        have hX : (0:ℝ)≤X := hx.trans hxX
        have hZ : (0:ℝ)≤Z := hz.trans hzZ
        gcongr
      have hh := mul_le_mul_of_nonpos_left h1 hc
      convert hh using 1 <;> ring
    · exact (min_le_left _ _).trans (by positivity [le_of_not_ge hc])

theorem poly_corner_lower (L : List RatCoeff) {x z : ℝ} {X Z : ℚ}
    (hx : 0≤x) (hz : 0≤z) (hxX : x≤X) (hzZ : z≤Z) :
    (cornerLower L X Z:ℝ) ≤ polyEval L x z := by
  induction L with
  | nil => simp [polyEval,cornerLower]
  | cons a as ih =>
    change ((cornerTermLo X Z a + cornerLower as X Z:ℚ):ℝ) ≤ termEval x z a + polyEval as x z
    push_cast
    exact add_le_add (cornerTerm_lower a hx hz hxX hzZ) ih

open ThetaConcavity.Ray in
def transWeight (a : Coeff) : ℝ := |(a.1:ℝ)| *(1/4:ℝ)^a.2.1*(855/100:ℝ)^a.2.2

open ThetaConcavity.Ray in
def transMajor (L : List Coeff) (m : ℝ) : ℝ :=
  (L.map (fun a => transWeight a*m^(2*a.2.2))).sum

open ThetaConcavity.Ray in
theorem trans_poly_bound (L : List Coeff) {r q m : ℝ}
    (hr : 0≤r) (hr1 : r≤1/4) (hq : 0≤q) (hq1 : q≤855/100) (hm : 0≤m) :
    |ThetaConcavity.Ray.polyEval L r (m^2*q)| ≤ transMajor L m := by
  induction L with
  | nil => simp [ThetaConcavity.Ray.polyEval,transMajor]
  | cons a as ih =>
    have ha : |ThetaConcavity.Ray.coeffEval r (m^2*q) a| ≤ transWeight a*m^(2*a.2.2) := by
      unfold ThetaConcavity.Ray.coeffEval transWeight
      rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hr _),
          abs_of_nonneg (pow_nonneg (mul_nonneg (sq_nonneg _) hq) _)]
      calc
        _ ≤ |(a.1:ℝ)| *(1/4:ℝ)^a.2.1*(m^2*(855/100:ℝ))^a.2.2 := by gcongr
        _ = _ := by rw [mul_pow,← pow_mul];ring
    change |ThetaConcavity.Ray.coeffEval r (m^2*q) a + ThetaConcavity.Ray.polyEval as r (m^2*q)| ≤ _
    exact (abs_add_le ..).trans (add_le_add ha ih)

theorem mode3_growth (n : ℕ) : ((n+3:ℕ):ℝ) ≤ 3*(4/3:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (3:ℝ)≤((n+3:ℕ):ℝ) := by exact_mod_cast (show 3≤n+3 by omega)
    calc
      _ = ((n+3:ℕ):ℝ)+1 := by push_cast;ring
      _ ≤ (4/3:ℝ)*((n+3:ℕ):ℝ) := by linarith
      _ ≤ (4/3:ℝ)*(3*(4/3:ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ];ring

def transRatio : ℝ := (4/3)^12/(20:ℝ)^7

theorem transRatio_nonneg : 0≤transRatio := by unfold transRatio;positivity
theorem transRatio_lt_one : transRatio<1 := by norm_num [transRatio]

theorem exp_three_lower : (20:ℝ) ≤ exp 3 := by
  rw [show (3:ℝ)=((3:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  have h : (2.718:ℝ)≤exp 1 := by linarith [Real.exp_one_gt_d9]
  have hh := pow_le_pow_left₀ (by norm_num) h 3
  exact (by norm_num : (20:ℝ)≤(2.718:ℝ)^3).trans hh

theorem trans_exp_decay {q E : ℝ} (hq : 3≤q) (hE : exp (-8*q)≤E) (n : ℕ) :
    exp (-((((n+3:ℕ):ℝ)^2-1)*q)) ≤ E*((1/20:ℝ)^7)^n := by
  have hn : 7*n+8 ≤ (n+3)^2-1 := by
    have h := Nat.le_mul_self n
    have hh : (n+3)^2=n*n+6*n+9 := by ring
    omega
  have hk : (8:ℝ)+7*n ≤ ((n+3:ℕ):ℝ)^2-1 := by
    have h' : ((7*n+8:ℕ):ℝ) ≤ (((n+3)^2-1:ℕ):ℝ) := by exact_mod_cast hn
    have haux : 1≤(n+3)^2 := by omega
    rw [Nat.cast_sub haux] at h'
    push_cast at h' ⊢
    linarith
  have nq : 0 ≤ q := by linarith
  have nm : 0 ≤ (n:ℝ) := by positivity
  have hprod := mul_nonneg (sub_nonneg.mpr hq) nm
  have hprod' := mul_nonneg (sub_nonneg.mpr hk) nq
  have he : exp (-((((n+3:ℕ):ℝ)^2-1)*q)) ≤ exp (-8*q-21*n) := by
    apply exp_le_exp.mpr
    nlinarith
  have hi : exp (-21)≤(1/20:ℝ)^7 := by
    rw [show (-21:ℝ) = -((7:ℕ):ℝ)*3 by norm_num, neg_mul,exp_neg,exp_nat_mul,← inv_pow]
    have h := (inv_le_inv₀ (exp_pos 3) (by norm_num : 0<(20:ℝ))).2 exp_three_lower
    simpa [one_div] using pow_le_pow_left₀ (by positivity) h 7
  calc
    _ ≤ _ := he
    _ = exp (-8*q)*(exp (-21))^n := by
      rw [sub_eq_add_neg,exp_add,show -(21*(n:ℝ))=(n:ℝ)*(-21) by ring,exp_nat_mul]
    _ ≤ _ := mul_le_mul hE (pow_le_pow_left₀ (exp_nonneg _) hi _) (by positivity)
      ((exp_nonneg _).trans hE)

open ThetaConcavity.Ray in
def transTailConst (L : List Coeff) : ℝ :=
  (L.map (fun a => transWeight a*(3:ℝ)^(2+2*a.2.2))).sum

open ThetaConcavity.Ray in
theorem trans_tail_poly_major (L : List Coeff) (n : ℕ) (hj : ∀ a∈L, a.2.2≤5) :
    transMajor L ((n+3:ℕ):ℝ)*((n+3:ℕ):ℝ)^2 ≤
      transTailConst L * (((4/3:ℝ)^12)^n) := by
  induction L with
  | nil => simp [transMajor,transTailConst]
  | cons a as ih =>
    have hd : 2+2*a.2.2≤12 := by have := hj a (by simp);omega
    have ha : ((n+3:ℕ):ℝ)^(2+2*a.2.2) ≤ (3:ℝ)^(2+2*a.2.2)*((4/3:ℝ)^12)^n := by
      calc
        _ ≤ (3*(4/3:ℝ)^n)^(2+2*a.2.2) := pow_le_pow_left₀ (by positivity) (mode3_growth n) _
        _ = (3:ℝ)^(2+2*a.2.2)*((4/3:ℝ)^(2+2*a.2.2))^n := by
          rw [mul_pow,← pow_mul,show n*(2+2*a.2.2)=(2+2*a.2.2)*n by ring,pow_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (show (1:ℝ)≤4/3 by norm_num) hd) _)
          (by positivity)
    have h := mul_le_mul_of_nonneg_left ha (show 0≤transWeight a by unfold transWeight;positivity)
    have hh := ih (fun a' ha' => hj a' (List.mem_cons_of_mem _ ha'))
    simp only [transMajor,transTailConst,List.map_cons,List.sum_cons] at *
    rw [show (2+2*a.2.2:ℕ)=2*a.2.2+2 by omega,pow_add] at h
    calc
      _ = (transWeight a*↑(n+3:ℕ)^(2*a.2.2)*↑(n+3:ℕ)^2) +
        ((List.map (fun a => transWeight a*↑(n+3:ℕ)^(2*a.2.2)) as).sum * ↑(n+3:ℕ)^2) := by ring
      _ ≤ _ := by
        rw [add_mul]
        apply add_le_add _ hh
        convert h using 1 <;> ring
open ThetaLevelNine.Analysis in
def epsilon (r : ℝ) : ℝ := 4*exp (-3*q 1 r)

open ThetaLevelNine.Analysis in
def rho (j : ℕ) (r : ℝ) : ℝ := ∑' n : ℕ, normalizedMode j r (n+2)

open ThetaLevelNine.Analysis in
theorem two_mode_decomposition (j : ℕ) (r : ℝ) :
    A j r = p j r (q 1 r)+epsilon r*p j r (4*q 1 r)+rho j r := by
  unfold A rho epsilon
  rw [← (normalized_summable j r).sum_add_tsum_nat_add 2]
  norm_num [Finset.sum_range_succ,normalizedMode] <;> ring

open ThetaConcavity.Ray in
theorem transTailConst_nonneg (L : List Coeff) : 0≤transTailConst L := by
  induction L with
  | nil => simp [transTailConst]
  | cons a as ih =>
    simp only [transTailConst,List.map_cons,List.sum_cons] at *
    exact add_nonneg (by unfold transWeight;positivity) ih

open ThetaLevelNine.Analysis ThetaConcavity.Ray in
theorem rho_bound (L : List Coeff) (j : ℕ) {r E : ℝ} (hr : 0≤r) (hr1 : r≤1/4)
    (hq : 3≤q 1 r) (hq1 : q 1 r≤855/100)
    (hE : exp (-8*q 1 r)≤E)
    (heval : ∀ x y, ThetaConcavity.Ray.polyEval L x y = p j x y)
    (hj : ∀ a∈L,a.2.2≤5) :
    |rho j r| ≤ E*transTailConst L/(1-transRatio) := by
  have hE0 : 0≤E := (exp_nonneg _).trans hE
  have hM := transTailConst_nonneg L
  have hb (n : ℕ) : |normalizedMode j r (n+2)| ≤ E*transTailConst L*transRatio^n := by
    let m : ℝ := ((n+3:ℕ):ℝ)
    have hm0 : 0≤m := by dsimp [m];positivity
    have hp := trans_poly_bound L hr hr1 (by linarith : 0≤q 1 r) hq1 hm0
    rw [heval] at hp
    have he := trans_exp_decay hq hE n
    have hpoly := trans_tail_poly_major L n hj
    unfold normalizedMode
    rw [show n+2+1=n+3 by omega,neg_mul,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg m),abs_of_nonneg (exp_nonneg _)]
    change m^2*exp (-((m^2-1)*q 1 r))* |p j r (m^2*q 1 r)| ≤ _
    calc
      _ ≤ m^2*(E*((1/20:ℝ)^7)^n)*transMajor L m := by gcongr
      _ = E*((1/20:ℝ)^7)^n*(transMajor L m*m^2) := by ring
      _ ≤ E*((1/20:ℝ)^7)^n*(transTailConst L*((4/3:ℝ)^12)^n) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = E*transTailConst L*(((1/20:ℝ)^7)*((4/3:ℝ)^12))^n := by rw [mul_pow];ring
      _ = _ := by rw [show (1/20:ℝ)^7*(4/3)^12=transRatio by norm_num [transRatio]]
  have hg := (summable_geometric_of_lt_one transRatio_nonneg transRatio_lt_one).mul_left (E*transTailConst L)
  have hs : Summable (fun n : ℕ => |normalizedMode j r (n+2)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hg
  unfold rho
  calc
    _ ≤ ∑' n : ℕ, |normalizedMode j r (n+2)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun n : ℕ => normalizedMode j r (n+2))
        (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ ∑' n : ℕ, E*transTailConst L*transRatio^n := hs.tsum_le_tsum hb hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one transRatio_nonneg transRatio_lt_one];ring

open ThetaLevelNine.Analysis ThetaConcavity.Ray in
theorem two_mode_abs (L : List Coeff) (j : ℕ) {r e : ℝ} (hr : 0≤r) (hr1 : r≤1/4)
    (hq : 0≤q 1 r) (hq1 : q 1 r≤855/100) (he : epsilon r≤e)
    (heval : ∀ x y, ThetaConcavity.Ray.polyEval L x y = p j x y) :
    |p j r (q 1 r)+epsilon r*p j r (4*q 1 r)| ≤ transMajor L 1+e*transMajor L 2 := by
  have hp := trans_poly_bound L hr hr1 hq hq1 (by norm_num : 0≤(1:ℝ))
  have hp' := trans_poly_bound L hr hr1 hq hq1 (by norm_num : 0≤(2:ℝ))
  rw [heval] at hp hp'
  have h1 : |p j r (q 1 r)|≤transMajor L 1 := by simpa using hp
  have h2 : |p j r (4*q 1 r)|≤transMajor L 2 := by norm_num at hp';exact hp'
  have he0 : 0≤epsilon r := by unfold epsilon;positivity
  calc
    _ ≤ |p j r (q 1 r)|+|epsilon r*p j r (4*q 1 r)| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg he0]
      exact add_le_add h1 (mul_le_mul he h2 (abs_nonneg _) (he0.trans he))

end
end ThetaConcavity.Transition
