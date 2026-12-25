module
public import MomentNormalization
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
namespace ThetaConcavity
open Real Matrix Finset MeasureTheory Equiv
noncomputable section

abbrev Perm3 := Equiv.Perm (Fin 3)
def signR (s : Perm3) : ℝ := ((s.sign:ℤ):ℝ)

theorem signR_mul_self (s : Perm3) : signR s*signR s=1 := by
  unfold signR
  have h := Units.inv_mul s.sign
  have h' : s.sign⁻¹=s.sign := by
    rw [← Equiv.Perm.sign_inv, Equiv.Perm.sign_inv]
    exact Int.units_inv_eq_self _
  rw [h'] at h
  exact_mod_cast h

theorem perm_product_sum_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ t : Perm3, ∑ s : Perm3, signR t*signR s*(∏ i, M (s i) (t i)))=6*M.det := by
  calc
    _ = ∑ t : Perm3, signR t *
        (M.submatrix id t).det := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Matrix.det_apply',Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp [signR,Matrix.submatrix_apply]
      ring
    _ = ∑ _t : Perm3, M.det := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Matrix.det_permute']
      change signR t*(signR t*M.det)=M.det
      rw [←mul_assoc,signR_mul_self,one_mul]
    _ = _ := by norm_num [Fintype.card_perm,Nat.factorial]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def coord3 (z : X×(X×X)) (i : Fin 3) : X := ![z.1,z.2.1,z.2.2] i

def moments3 (f g : Fin 3→X→ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ∫ x, f i x*g j x ∂μ

def andreiefTerm (f g : Fin 3→X→ℝ) (s t : Perm3) (z : X×(X×X)) : ℝ :=
  signR t*signR s*(∏ i, f (s i) (coord3 z i)*g (t i) (coord3 z i))

theorem andreiefTerm_integrable (f g : Fin 3→X→ℝ)
    (h : ∀ i j, Integrable (fun x=>f i x*g j x) μ) (s t : Perm3) :
    Integrable (andreiefTerm f g s t) (μ.prod (μ.prod μ)) := by
  have h0 := h (s 0) (t 0)
  have h1 := h (s 1) (t 1)
  have h2 := h (s 2) (t 2)
  have hh := h0.mul_prod (h1.mul_prod h2)
  have hc := hh.const_mul (signR t*signR s)
  convert hc using 1
  funext z
  simp [andreiefTerm,Fin.prod_univ_three,coord3]
  exact Or.inl (by ring)

theorem andreiefTerm_integral [SFinite μ] (f g : Fin 3→X→ℝ) (s t : Perm3) :
    (∫ z, andreiefTerm f g s t z ∂(μ.prod (μ.prod μ))) =
      signR t*signR s*(∏ i, moments3 μ f g (s i) (t i)) := by
  unfold andreiefTerm
  simp only [Fin.prod_univ_three,coord3]
  rw [show (fun z : X×(X×X) => signR t*signR s*
      ((f (s 0) (![z.1,z.2.1,z.2.2] 0)*g (t 0) (![z.1,z.2.1,z.2.2] 0))*
      (f (s 1) (![z.1,z.2.1,z.2.2] 1)*g (t 1) (![z.1,z.2.1,z.2.2] 1))*
      (f (s 2) (![z.1,z.2.1,z.2.2] 2)*g (t 2) (![z.1,z.2.1,z.2.2] 2)))) =
      fun z => (signR t*signR s)*((f (s 0) z.1*g (t 0) z.1)*
        ((f (s 1) z.2.1*g (t 1) z.2.1)*(f (s 2) z.2.2*g (t 2) z.2.2))) by
        funext z; simp; exact Or.inl (by ring)]
  unfold moments3
  rw [integral_const_mul]
  have h := integral_prod_mul (μ:=μ) (ν:=μ.prod μ)
    (fun x => f (s 0) x*g (t 0) x)
    (fun y => (f (s 1) y.1*g (t 1) y.1)*(f (s 2) y.2*g (t 2) y.2))
  have h2 := integral_prod_mul (μ:=μ) (ν:=μ)
    (fun x => f (s 1) x*g (t 1) x)
    (fun x => f (s 2) x*g (t 2) x)
  rw [h,h2]
  ring

theorem andreief_pointwise (f g : Fin 3→X→ℝ) (z : X×(X×X)) :
    (Matrix.of fun i j : Fin 3 => f i (coord3 z j)).det *
    (Matrix.of fun i j : Fin 3 => g i (coord3 z j)).det =
    ∑ t : Perm3, ∑ s : Perm3, andreiefTerm f g s t z := by
  rw [Matrix.det_apply',Matrix.det_apply',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  simp [andreiefTerm,signR,Finset.prod_mul_distrib]
  ring

theorem andreief3 [SFinite μ] (f g : Fin 3→X→ℝ)
    (h : ∀ i j, Integrable (fun x=>f i x*g j x) μ) :
    (∫ z, (Matrix.of fun i j : Fin 3 => f i (coord3 z j)).det *
           (Matrix.of fun i j : Fin 3 => g i (coord3 z j)).det ∂(μ.prod (μ.prod μ))) =
      6*(moments3 μ f g).det := by
  simp_rw [andreief_pointwise]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum Finset.univ (fun s _=>andreiefTerm_integrable μ f g h s _),
      andreiefTerm_integral]
    exact perm_product_sum_det _
  · intro t _
    exact integrable_finsetSum _ fun s _ => andreiefTerm_integrable μ f g h s t

end
end ThetaConcavity
