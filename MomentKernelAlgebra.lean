module
public import RankFiveBoundary
@[expose] public section
namespace ThetaConcavity
open Real Matrix Polynomial
noncomputable section

/-- The algebraic Wronskian identity in the Csordas–Dimitrov moment criterion.
Here a = (log S)' and b,c,d are its next three derivatives. -/
theorem moment_wr_ratio (a b c d : ℝ) (hb : b≠0) :
  (-2*b)*(-4*(d+2*b^2+2*a*c))-(-2*c)*(-4*(c+2*a*b)) =
  8*b^2*(2*b+d/b-(c/b)^2) := by
  field_simp [hb]
  ring

/-- The sign-relevant determinant for columns 1,h₂,h₃ at an ordered triple.
It is equivalent to the ordering of consecutive secant slopes. -/
theorem ordered_determinant_negative {v0 v1 v2 w0 w1 w2 : ℝ}
    (hv01 : v0<v1) (hv12 : v1<v2)
    (hsec : (w2-w1)/(v2-v1)<(w1-w0)/(v1-v0)) :
    (!![1,1,1;v0,v1,v2;w0,w1,w2] : Matrix (Fin 3) (Fin 3) ℝ).det<0 := by
  have h01 : 0<v1-v0 := sub_pos.mpr hv01
  have h12 : 0<v2-v1 := sub_pos.mpr hv12
  have hm := (div_lt_div_iff₀ h12 h01).mp hsec
  simp [Matrix.det_fin_three]
  nlinarith

/-- Desnanot–Jacobi for this Hankel minor, in the normalization used
for second-order Turan inequalities. -/
theorem double_turan_algebra (g0 g1 g2 g3 g4 : ℝ) :
    (g2^2-g1*g3)^2-(g1^2-g0*g2)*(g3^2-g2*g4) =
      -g2*(!![g0,g1,g2;g1,g2,g3;g2,g3,g4] : Matrix (Fin 3) (Fin 3) ℝ).det := by
  simp [Matrix.det_fin_three]
  ring

theorem double_turan_of_hankel_nonpos {g0 g1 g2 g3 g4 : ℝ} (hg : 0≤g2)
    (hdet : (!![g0,g1,g2;g1,g2,g3;g2,g3,g4] : Matrix (Fin 3) (Fin 3) ℝ).det≤0) :
    0≤ (g2^2-g1*g3)^2-(g1^2-g0*g2)*(g3^2-g2*g4) := by
  rw [double_turan_algebra]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hg) hdet

/-- Generalized secant criterion, derived via two ordinary Cauchy mean-value
applications. Used for the sign of the moment determinant. -/
theorem ordered_curve_determinant_negative (v w : ℝ→ℝ)
    (hv : DifferentiableOn ℝ v (Set.Ioi 0))
    (hw : DifferentiableOn ℝ w (Set.Ioi 0))
    (hvpos : ∀ x, 0<x → 0<deriv v x)
    (hratio : StrictAntiOn (fun x => deriv w x/deriv v x) (Set.Ioi 0))
    {a b c : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) :
    (!![1,1,1;v a,v b,v c;w a,w b,w c] : Matrix (Fin 3) (Fin 3) ℝ).det<0 := by
  have hs : StrictMonoOn v (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) hv.continuousOn
    intro x hx
    exact hvpos x (interior_subset hx)
  have hb : 0<b := ha.trans hab
  have hc : 0<c := hb.trans hbc
  have hvab := hs ha hb hab
  have hvbc := hs hb hc hbc
  have subab : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hx => ha.trans_le hx.1
  have subbc : Set.Icc b c ⊆ Set.Ioi 0 := fun _ hx => hb.trans_le hx.1
  obtain ⟨x,hx,hxq⟩ := exists_ratio_deriv_eq_ratio_slope w hab
      (hw.continuousOn.mono subab) (hw.mono (Set.Ioo_subset_Icc_self.trans subab)) v
      (hv.continuousOn.mono subab) (hv.mono (Set.Ioo_subset_Icc_self.trans subab))
  obtain ⟨y,hy,hyq⟩ := exists_ratio_deriv_eq_ratio_slope w hbc
      (hw.continuousOn.mono subbc) (hw.mono (Set.Ioo_subset_Icc_self.trans subbc)) v
      (hv.continuousOn.mono subbc) (hv.mono (Set.Ioo_subset_Icc_self.trans subbc))
  have hx0 : 0<x := ha.trans hx.1
  have hy0 : 0<y := hb.trans hy.1
  have hxy : x<y := hx.2.trans hy.1
  have h1 : (w b-w a)/(v b-v a)=deriv w x/deriv v x := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hvab.ne') (hvpos x hx0).ne').mpr
    linarith only [hxq]
  have h2 : (w c-w b)/(v c-v b)=deriv w y/deriv v y := by
    apply (div_eq_div_iff (sub_ne_zero.mpr hvbc.ne') (hvpos y hy0).ne').mpr
    linarith only [hyq]
  apply ordered_determinant_negative hvab hvbc
  rw [h1,h2]
  exact hratio hx0 hy0 hxy

end
end ThetaConcavity
