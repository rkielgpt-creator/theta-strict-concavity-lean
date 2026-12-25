module

public import TaylorCertificate
public import ExponentialCertificate
public import RayCertificate

@[expose] public section
namespace ThetaConcavity.Coefficients
open Polynomial Real
open ThetaLevelNine.Analysis ThetaConcavity.ComplexAnalysis
noncomputable section

def pstep : ℕ → ℝ[X]
  | 0 => C 2*X-C 3
  | n+1 => step 5 (pstep n)

theorem step_X (P : ℝ[X]) : step 1 (X*P) = X*step 5 P := by
  norm_num [step,Polynomial.derivative_mul,Polynomial.C_ofNat] <;> ring

theorem phi_iterated (n : ℕ) : iteratedDeriv n phi = series 1 (X*pstep n) := by
  induction n with
  | zero => exact funext phi_eq_series
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,pstep]
    funext r
    rw [(series_deriv 1 (X*pstep n) r).deriv,step_X]

theorem phi_coeff_exact (n : ℕ) :
    ((2*n).factorial:ℝ)*evenCoeff n =
      ∑' m : ℕ, exp (-Real.pi*((m+1:ℕ):ℝ)^2) *
        (Real.pi*((m+1:ℕ):ℝ)^2) * (pstep (2*n)).eval (Real.pi*((m+1:ℕ):ℝ)^2) := by
  rw [evenCoeff_phi_deriv,phi_iterated]
  unfold series
  apply tsum_congr
  intro m
  simp [mode,q] <;> ring

def coeffStep (L : List ℤ) : List ℤ :=
  (List.range (L.length+1)).map (fun (j : ℕ) =>
    (4*(j:ℤ)+5)*(L[j]?.getD 0) -
    (if j=0 then 0 else 4*(L[j-1]?.getD 0)))

def coeffs : ℕ → List ℤ
  | 0 => [-3,2]
  | n+1 => coeffStep (coeffs n)

theorem coeffs_length (n : ℕ) : (coeffs n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coeffs,coeffStep,ih] <;> omega

theorem step_coeff_zero (P : ℝ[X]) : (step 5 P).coeff 0 = 5*P.coeff 0 := by
  simp [step,sub_mul,mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_C_mul] <;> ring

theorem step_coeff_succ (P : ℝ[X]) (j : ℕ) :
    (step 5 P).coeff (j+1) = (4*(j+1:ℝ)+5)*P.coeff (j+1)-4*P.coeff j := by
  simp [step,sub_mul,mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,Polynomial.coeff_derivative] <;> ring

theorem coeffStep_get (L : List ℤ) (j : ℕ) :
    (coeffStep L)[j]?.getD 0 =
      (4*(j:ℤ)+5)*(L[j]?.getD 0) - (if j=0 then 0 else 4*(L[j-1]?.getD 0)) := by
  by_cases hj : j < L.length+1
  · simp [coeffStep,List.getElem?_map,List.getElem?_range,hj]
  · have hj' : L.length+1 ≤ j := by omega
    have h1 : L[j]? = none := List.getElem?_eq_none (by omega)
    have h2 : L[j-1]? = none := List.getElem?_eq_none (by omega)
    have h3 : (coeffStep L)[j]? = none := List.getElem?_eq_none (by simp [coeffStep];omega)
    simp [h1,h2,h3]

theorem pstep_coeff (n j : ℕ) :
    (pstep n).coeff j = ((coeffs n)[j]?.getD 0:ℤ) := by
  induction n generalizing j with
  | zero =>
    rcases j with _ | _ | j
    all_goals simp [pstep,coeffs,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_C]
  | succ n ih =>
    rw [pstep,coeffs,coeffStep_get]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    push_cast
    rcases j with _ | j
    · simp [step_coeff_zero,ih]
    · rw [step_coeff_succ,ih,ih]
      simp <;> ring

theorem pstep_degree (n : ℕ) : (pstep n).natDegree ≤ n+1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [pstep_coeff,List.getElem?_eq_none]
  · simp
  · rw [coeffs_length]; omega

open ThetaConcavity.Enclosure in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem expNegPi_enclosure :
    (216069591318861248870499/5000000000000000000000000:ℝ) ≤ exp (-Real.pi) ∧
    exp (-Real.pi) ≤ (10803479565943062443633/250000000000000000000000:ℝ) := by
  let lo : ℝ := 3.14159265358979323846
  let hi : ℝ := 3.14159265358979323847
  have hb := pi_bracket
  have hlo := exp_scaling_bracket (x:=lo) (m:=4) (n:=35) (by norm_num [lo]) (by decide) (by norm_num [lo]) (by decide)
  have hhi := exp_scaling_bracket (x:=hi) (m:=4) (n:=35) (by norm_num [hi]) (by decide) (by norm_num [hi]) (by decide)
  have h1 : exp Real.pi ≤ 1/(216069591318861248870499/5000000000000000000000000:ℝ) := calc
    _ ≤ exp hi := exp_le_exp.mpr hb.2
    _ ≤ _ := hhi.2
    _ ≤ _ := by norm_num [hi,expPartial,expError,Finset.sum_range_succ,Nat.factorial]
  have h2 : 1/(10803479565943062443633/250000000000000000000000:ℝ) ≤ exp Real.pi := calc
    _ ≤ (expPartial (lo/4) 35)^4 := by norm_num [lo,expPartial,Finset.sum_range_succ,Nat.factorial]
    _ ≤ _ := hlo.1
    _ ≤ _ := exp_le_exp.mpr hb.1
  rw [Real.exp_neg]
  constructor
  · exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by simpa [one_div] using h1)
  · exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by simpa [one_div] using h2)

open ThetaConcavity.Compact in
theorem pstep_evalList (n : ℕ) (x : ℝ) : (pstep n).eval x = evalList x (coeffs n) := by
  rw [Polynomial.eval_eq_sum_range,evalList_sum,coeffs_length]
  calc
    _ = ∑ j ∈ Finset.range (n+2), (pstep n).coeff j*x^j := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by have := pstep_degree n; omega)
      · intro j hj hj'
        have hh : (pstep n).natDegree < j := by simp only [Finset.mem_range,not_lt] at hj';omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hh,zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pstep_coeff]

structure QI where
  lo : ℚ
  hi : ℚ

def QI.toReal (I : QI) : ThetaConcavity.Interval.I := ⟨I.lo,I.hi⟩
def QI.pt (c : ℚ) : QI := ⟨c,c⟩
def QI.add (a b : QI) : QI := ⟨a.lo+b.lo,a.hi+b.hi⟩
def QI.mul (a b : QI) : QI :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

open ThetaConcavity.Interval in
theorem QI.pt_sound (c : ℚ) : Mem (c:ℝ) (QI.toReal (QI.pt c)) := by
  exact ⟨le_rfl,le_rfl⟩

open ThetaConcavity.Interval in
theorem QI.add_sound {a b : QI} {x y : ℝ} (hx : Mem x a.toReal) (hy : Mem y b.toReal) :
    Mem (x+y) (QI.add a b).toReal := by
  simpa [QI.toReal,QI.add,Interval.add] using ThetaConcavity.Interval.add_sound hx hy

open ThetaConcavity.Interval in
theorem QI.mul_sound {a b : QI} {x y : ℝ} (hx : Mem x a.toReal) (hy : Mem y b.toReal) :
    Mem (x*y) (QI.mul a b).toReal := by
  have h := Interval.mul_sound hx hy
  simp [Mem,QI.toReal,QI.mul,ThetaConcavity.Interval.mul] at h ⊢
  exact h

def qBracket (m : ℕ) : QI :=
    ⟨(3.14159265358979323846:ℚ)*(m:ℚ)^2, (3.14159265358979323847:ℚ)*(m:ℚ)^2⟩

def expBracket (m : ℕ) : QI :=
    ⟨(216069591318861248870499/5000000000000000000000000:ℚ)^(m^2),
      (10803479565943062443633/250000000000000000000000:ℚ)^(m^2)⟩

open ThetaConcavity.Interval in
theorem qBracket_sound (m : ℕ) : Mem (Real.pi*(m:ℝ)^2) (qBracket m).toReal := by
  unfold Mem qBracket QI.toReal
  push_cast
  constructor
  · exact mul_le_mul_of_nonneg_right Real.pi_gt_d20.le (by positivity)
  · exact mul_le_mul_of_nonneg_right Real.pi_lt_d20.le (by positivity)

open ThetaConcavity.Interval in
theorem expBracket_sound (m : ℕ) : Mem (exp (-Real.pi*(m:ℝ)^2)) (expBracket m).toReal := by
  unfold Mem expBracket QI.toReal
  push_cast
  rw [show -Real.pi*(m:ℝ)^2 = ((m^2:ℕ):ℝ)*(-Real.pi) by push_cast;ring,
    Real.exp_nat_mul]
  constructor
  · exact pow_le_pow_left₀ (by norm_num) expNegPi_enclosure.1 _
  · exact pow_le_pow_left₀ (Real.exp_nonneg _) expNegPi_enclosure.2 _

def hornerI (z : QI) : List ℤ → QI
  | [] => QI.pt 0
  | a::as => QI.add (QI.pt a) (QI.mul z (hornerI z as))

open ThetaConcavity.Interval ThetaConcavity.Compact in
theorem horner_sound (L : List ℤ) {z : QI} {x : ℝ} (hx : Mem x z.toReal) :
    Mem (evalList x L) (hornerI z L).toReal := by
  induction L with
  | nil => simpa [evalList,hornerI] using QI.pt_sound 0
  | cons a as ih =>
    exact QI.add_sound (QI.pt_sound a) (QI.mul_sound hx ih)

def termI (n m : ℕ) : QI :=
  QI.mul (expBracket m) (QI.mul (qBracket m) (hornerI (qBracket m) (coeffs (2*n))))

def term (n m : ℕ) : ℝ :=
    exp (-Real.pi*(m:ℝ)^2) * (Real.pi*(m:ℝ)^2)*(pstep (2*n)).eval (Real.pi*(m:ℝ)^2)

open ThetaConcavity.Interval in
theorem term_sound (n m : ℕ) : Mem (term n m) (termI n m).toReal := by
  unfold term termI
  rw [mul_assoc,pstep_evalList]
  exact QI.mul_sound (expBracket_sound m) (QI.mul_sound (qBracket_sound m)
    (horner_sound _ (qBracket_sound m)))

def finiteI (n : ℕ) : ℕ → QI
  | 0 => QI.pt 0
  | k+1 => QI.add (finiteI n k) (termI n (k+1))

open ThetaConcavity.Interval in
theorem finiteI_sound (n k : ℕ) :
    Mem (∑ j ∈ Finset.range k, term n (j+1)) (finiteI n k).toReal := by
  induction k with
  | zero => simpa [finiteI] using QI.pt_sound 0
  | succ k ih =>
    rw [Finset.sum_range_succ,finiteI]
    exact QI.add_sound ih (term_sound n (k+1))

def absCoeffSumQ (n : ℕ) : ℚ :=
  ((List.range (n+2)).map (fun j => |(((coeffs n)[j]?.getD 0:ℤ):ℚ)|)).sum

theorem absCoeffSum_cast (n : ℕ) :
    (absCoeffSumQ n:ℝ) = ∑ j ∈ Finset.range (n+2), |(((coeffs n)[j]?.getD 0:ℤ):ℝ)| := by
  have h (f : ℕ → ℚ) (m : ℕ) : ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  rw [absCoeffSumQ,h]
  push_cast
  rfl

theorem absCoeffSum_nonneg (n : ℕ) : 0 ≤ (absCoeffSumQ n:ℝ) := by
  rw [absCoeffSum_cast]
  exact Finset.sum_nonneg (fun j _ => abs_nonneg _)

open ThetaConcavity.Compact in
theorem pstep_eval_abs (n : ℕ) {x : ℝ} (hx : 1≤x) :
    |(pstep n).eval x| ≤ (absCoeffSumQ n:ℝ)*x^(n+1) := by
  rw [pstep_evalList,evalList_sum,coeffs_length,absCoeffSum_cast,Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+2), |(((coeffs n)[j]?.getD 0:ℤ):ℝ)*x^j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤x) _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by have := Finset.mem_range.mp hj;omega)) (abs_nonneg _)

def tailTermMajor (n m : ℕ) : ℝ :=
  (absCoeffSumQ (2*n):ℝ)*(4*(m:ℝ)^2)^(2*n+2)*(1/20:ℝ)^(m^2)

theorem term_tail_bound (n m : ℕ) (hm : 1≤m) :
    |term n m| ≤ tailTermMajor n m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hq : 1≤Real.pi*(m:ℝ)^2 := by
    have h := Real.pi_gt_three
    nlinarith [sq_nonneg ((m:ℝ)-1)]
  have hqhi : Real.pi*(m:ℝ)^2 ≤ 4*(m:ℝ)^2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity)
  have he : exp (-Real.pi*(m:ℝ)^2) ≤ (1/20:ℝ)^(m^2) := by
    rw [show -Real.pi*(m:ℝ)^2 = ((m^2:ℕ):ℝ)*(-Real.pi) by push_cast;ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg _) (expNegPi_enclosure.2.trans (by norm_num)) _
  unfold term tailTermMajor
  rw [abs_mul,abs_mul,abs_of_nonneg (exp_nonneg _),abs_of_nonneg (by positivity : 0≤Real.pi*(m:ℝ)^2)]
  calc
    _ ≤ (1/20:ℝ)^(m^2)*(4*(m:ℝ)^2)*
      ((absCoeffSumQ (2*n):ℝ)*(Real.pi*(m:ℝ)^2)^(2*n+1)) := by
      gcongr
      exact pstep_eval_abs (2*n) hq
    _ ≤ (1/20:ℝ)^(m^2)*(4*(m:ℝ)^2)*
      ((absCoeffSumQ (2*n):ℝ)*(4*(m:ℝ)^2)^(2*n+1)) := by
      gcongr
      exact absCoeffSum_nonneg _
    _ = _ := by rw [show 2*n+2=(2*n+1)+1 by omega,pow_succ]; ring

theorem tailTermMajor_nonneg (n m : ℕ) : 0 ≤ tailTermMajor n m := by
  unfold tailTermMajor
  positivity [absCoeffSum_nonneg (2*n)]

theorem tailTermMajor_ratio {n m : ℕ} (hn : n≤22) (hm : 13≤m) :
    tailTermMajor n (m+1) ≤ tailTermMajor n m/2 := by
  have hm' : (13:ℝ) ≤ m := by exact_mod_cast hm
  have hf : ((m+1:ℕ):ℝ) ≤ (14/13:ℝ)*m := by push_cast;linarith
  have hpow : (4*((m+1:ℕ):ℝ)^2)^(2*n+2) ≤
      (14/13:ℝ)^92*(4*(m:ℝ)^2)^(2*n+2) := by
    have hbase : 4*((m+1:ℕ):ℝ)^2 ≤ (14/13:ℝ)^2*(4*(m:ℝ)^2) := by
      have h := pow_le_pow_left₀ (by positivity) hf 2
      rw [mul_pow] at h
      nlinarith
    calc
      _ ≤ (((14/13:ℝ)^2)*(4*(m:ℝ)^2))^(2*n+2) := pow_le_pow_left₀ (by positivity) hbase _
      _ = (14/13:ℝ)^(2*(2*n+2))*(4*(m:ℝ)^2)^(2*n+2) := by rw [mul_pow,pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hdec : (1/20:ℝ)^(2*m+1) ≤ (1/20:ℝ)^27 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold tailTermMajor
  rw [show (1/20:ℝ)^((m+1)^2)=(1/20:ℝ)^(m^2)*(1/20:ℝ)^(2*m+1) by rw [← pow_add];congr 1;ring]
  calc
    _ ≤ ((absCoeffSumQ (2*n):ℝ)*((14/13:ℝ)^92*(4*(m:ℝ)^2)^(2*n+2)))*
        ((1/20:ℝ)^(m^2)*(1/20:ℝ)^27) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hpow (absCoeffSum_nonneg _)
      · exact mul_le_mul_of_nonneg_left hdec (by positivity)
      · positivity
      · positivity [absCoeffSum_nonneg (2*n)]
    _ = ((14/13:ℝ)^92*(1/20:ℝ)^27)*((absCoeffSumQ (2*n):ℝ)*
        (4*(m:ℝ)^2)^(2*n+2)*(1/20:ℝ)^(m^2)) := by ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show (14/13:ℝ)^92*(1/20:ℝ)^27≤1/2 by norm_num)
        (show 0≤(absCoeffSumQ (2*n):ℝ)*(4*(m:ℝ)^2)^(2*n+2)*(1/20:ℝ)^(m^2) by
          positivity [absCoeffSum_nonneg (2*n)])
      convert h using 1 <;> ring

theorem tailTermMajor_geometric {n : ℕ} (hn : n≤22) (k : ℕ) :
    tailTermMajor n (k+13) ≤ tailTermMajor n 13*(1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = tailTermMajor n ((k+13)+1) := by congr 1
      _ ≤ tailTermMajor n (k+13)/2 := tailTermMajor_ratio hn (by omega)
      _ ≤ (tailTermMajor n 13*(1/2:ℝ)^k)/2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = _ := by rw [pow_succ];ring

theorem true_tail_bound {n : ℕ} (hn : n≤22) :
    |∑' k : ℕ, term n (k+13)| ≤ 2*tailTermMajor n 13 := by
  have hb (k : ℕ) : |term n (k+13)| ≤ tailTermMajor n 13*(1/2:ℝ)^k :=
    (term_tail_bound n (k+13) (by omega)).trans (tailTermMajor_geometric hn k)
  have hs := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left (tailTermMajor n 13)
  have ha : Summable (fun k : ℕ => |term n (k+13)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hs
  calc
    _ ≤ ∑' k : ℕ, |term n (k+13)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun k : ℕ => term n (k+13))
        (by simpa only [Real.norm_eq_abs] using ha)
    _ ≤ ∑' k : ℕ, tailTermMajor n 13*(1/2:ℝ)^k := ha.tsum_le_tsum hb hs
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

theorem term_summable (n : ℕ) : Summable (fun k : ℕ => term n (k+1)) := by
  have h := mode_summable 1 (X*pstep (2*n)) 0
  convert h using 1
  funext k
  simp [mode,q,term] <;> ring

def tailRadiusQ (n : ℕ) : ℚ :=
  2*absCoeffSumQ (2*n)*(4*13^2:ℚ)^(2*n+2)*(1/20:ℚ)^(169:ℕ)

theorem tailRadiusQ_cast (n : ℕ) : (tailRadiusQ n:ℝ) = 2*tailTermMajor n 13 := by
  unfold tailRadiusQ tailTermMajor
  push_cast
  norm_num
  ring

def coefficientBracket (n : ℕ) : QI :=
  ⟨((finiteI n 12).lo-tailRadiusQ n)/((2*n).factorial:ℚ),
    ((finiteI n 12).hi+tailRadiusQ n)/((2*n).factorial:ℚ)⟩

open ThetaConcavity.Interval in
theorem coefficientBracket_sound {n : ℕ} (hn : n≤22) :
    Mem (evenCoeff n) (coefficientBracket n).toReal := by
  have hf := finiteI_sound n 12
  have ht := abs_le.mp (true_tail_bound hn)
  have he := phi_coeff_exact n
  have hs := term_summable n
  change ((2*n).factorial:ℝ)*evenCoeff n = ∑' k : ℕ, term n (k+1) at he
  rw [← hs.sum_add_tsum_nat_add 12] at he
  have hf0 : (0:ℝ)<((2*n).factorial:ℝ) := by positivity
  have hd : (tailRadiusQ n:ℝ)=2*tailTermMajor n 13 := tailRadiusQ_cast n
  simp only [Mem,QI.toReal] at hf
  unfold Mem coefficientBracket QI.toReal
  push_cast
  rw [hd]
  constructor
  · apply (div_le_iff₀ hf0).2
    linarith [hf.1,ht.1,he]
  · apply (le_div_iff₀ hf0).2
    linarith [hf.2,ht.2,he]

end
end ThetaConcavity.Coefficients
