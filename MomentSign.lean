module
public import MomentCurve
public import MomentAndreief
@[expose] public section
namespace ThetaConcavity
open Real Set Filter Matrix MeasureTheory
noncomputable section

def momentF (n : ℕ) (i : Fin 3) (u : ℝ) : ℝ :=
  u^(2*n+4+2*i.val)

def momentG (j : Fin 3) (u : ℝ) : ℝ :=
  ![4*iteratedDeriv 2 S (u^2), -2*iteratedDeriv 1 S (u^2), S (u^2)] j

def mat3 (f : Fin 3→ℝ→ℝ) (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => f i (![a,b,c] j)

theorem momentF_det (n : ℕ) (a b c : ℝ) :
    (mat3 (momentF n) a b c).det =
    (a^(2*n+4)*b^(2*n+4)*c^(2*n+4))*((b^2-a^2)*(c^2-a^2)*(c^2-b^2)) := by
  simp [mat3,momentF,Matrix.det_fin_three,pow_add]
  ring

theorem momentG_det (a b c : ℝ) :
    (mat3 momentG a b c).det =
      8*S (a^2)*S (b^2)*S (c^2)*
      (!![1,1,1;momentV (a^2),momentV (b^2),momentV (c^2);
               momentW (a^2),momentW (b^2),momentW (c^2)] :
        Matrix (Fin 3) (Fin 3) ℝ).det := by
  have ha := (S_pos (a^2)).ne'
  have hb := (S_pos (b^2)).ne'
  have hc := (S_pos (c^2)).ne'
  simp [mat3,momentG,momentV,momentW,Matrix.det_fin_three]
  field_simp
  ring

theorem moment_product_ordered_negative (n : ℕ) {a b c : ℝ}
    (ha : 0<a) (hab : a<b) (hbc : b<c) :
    (mat3 (momentF n) a b c).det * (mat3 momentG a b c).det < 0 := by
  rw [momentF_det,momentG_det]
  have hb : 0<b := lt_trans ha hab
  have hc : 0<c := lt_trans hb hbc
  have hd := actual_moment_curve_det_negative (a:=a^2) (b:=b^2) (c:=c^2)
    (by positivity) (by nlinarith) (by nlinarith)
  have h1 : 0 < b^2-a^2 := by nlinarith
  have h2 : 0 < c^2-a^2 := by nlinarith
  have h3 : 0 < c^2-b^2 := by nlinarith
  have hSa := S_pos (a^2)
  have hSb := S_pos (b^2)
  have hSc := S_pos (c^2)
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (by positivity) hd)

theorem mat3_det_swap12 (f : Fin 3→ℝ→ℝ) (a b c : ℝ) :
    (mat3 f b a c).det = -(mat3 f a b c).det := by
  simp [mat3,Matrix.det_fin_three]
  ring

theorem mat3_det_swap23 (f : Fin 3→ℝ→ℝ) (a b c : ℝ) :
    (mat3 f a c b).det = -(mat3 f a b c).det := by
  simp [mat3,Matrix.det_fin_three]
  ring

def momentProduct (n : ℕ) (a b c : ℝ) : ℝ :=
  (mat3 (momentF n) a b c).det * (mat3 momentG a b c).det

theorem momentProduct_swap12 (n : ℕ) (a b c : ℝ) :
    momentProduct n b a c = momentProduct n a b c := by
  unfold momentProduct
  rw [mat3_det_swap12 (momentF n) a b c,mat3_det_swap12 momentG a b c]
  ring

theorem momentProduct_swap23 (n : ℕ) (a b c : ℝ) :
    momentProduct n a c b = momentProduct n a b c := by
  unfold momentProduct
  rw [mat3_det_swap23 (momentF n) a b c,mat3_det_swap23 momentG a b c]
  ring

theorem momentProduct_eq12 (n : ℕ) (a c : ℝ) : momentProduct n a a c = 0 := by
  unfold momentProduct
  rw [momentF_det]
  ring

theorem momentProduct_eq23 (n : ℕ) (a b : ℝ) : momentProduct n a b b = 0 := by
  unfold momentProduct
  rw [momentF_det]
  ring

theorem momentProduct_nonpos (n : ℕ) {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    momentProduct n a b c ≤ 0 := by
  rcases lt_trichotomy a b with hab|rfl|hba
  · rcases lt_trichotomy b c with hbc|rfl|hcb
    · exact (moment_product_ordered_negative n ha hab hbc).le
    · rw [momentProduct_eq23]
    · rcases lt_trichotomy a c with hac|rfl|hca
      · rw [momentProduct_swap23 n a c b]
        exact (moment_product_ordered_negative n ha hac hcb).le
      · rw [momentProduct_swap23 n a a b,momentProduct_eq12]
      · rw [momentProduct_swap23 n a c b,momentProduct_swap12 n c a b]
        exact (moment_product_ordered_negative n hc hca hab).le
  · rw [momentProduct_eq12]
  · rcases lt_trichotomy a c with hac|rfl|hca
    · rw [momentProduct_swap12 n b a c]
      exact (moment_product_ordered_negative n hb hba hac).le
    · rw [momentProduct_swap12 n b a a,momentProduct_eq23]
    · rcases lt_trichotomy b c with hbc|rfl|hcb
      · rw [momentProduct_swap12 n b a c,momentProduct_swap23 n b c a]
        exact (moment_product_ordered_negative n hb hbc hca).le
      · rw [momentProduct_eq23]
      · rw [momentProduct_swap12 n b a c,momentProduct_swap23 n b c a,
          momentProduct_swap12 n c b a]
        exact (moment_product_ordered_negative n hc hcb hba).le

end
end ThetaConcavity
