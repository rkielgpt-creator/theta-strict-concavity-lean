module

public import ConcavityAnalysis
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

namespace ThetaConcavity
open Real Matrix
noncomputable section

/-! Exact algebraic certificates in DOI 10.5281/zenodo.21894122. -/

def hankel3 (a b c d e : ℝ) : ℝ := (!![a,b,c;b,c,d;c,d,e] : Matrix (Fin 3) (Fin 3) ℝ).det

def p0 (r q : ℝ) : ℝ := (-3:ℝ) + (2:ℝ)*q^1

def p1 (r q : ℝ) : ℝ := (-15:ℝ)*r^1 + (30:ℝ)*r^1*q^1 + (-8:ℝ)*r^1*q^2

def p2 (r q : ℝ) : ℝ := (15:ℝ)*r^1 + (-30:ℝ)*r^1*q^1 + (8:ℝ)*r^1*q^2 + (-75:ℝ)*r^2 + (330:ℝ)*r^2*q^1 + (-224:ℝ)*r^2*q^2 + (32:ℝ)*r^2*q^3

def p3 (r q : ℝ) : ℝ := (-45:ℝ)*r^1 + (90:ℝ)*r^1*q^1 + (-24:ℝ)*r^1*q^2 + (225:ℝ)*r^2 + (-990:ℝ)*r^2*q^1 + (672:ℝ)*r^2*q^2 + (-96:ℝ)*r^2*q^3 + (-375:ℝ)*r^3 + (3270:ℝ)*r^3*q^1 + (-4232:ℝ)*r^3*q^2 + (1440:ℝ)*r^3*q^3 + (-128:ℝ)*r^3*q^4

def p4 (r q : ℝ) : ℝ := (225:ℝ)*r^1 + (-450:ℝ)*r^1*q^1 + (120:ℝ)*r^1*q^2 + (-1125:ℝ)*r^2 + (4950:ℝ)*r^2*q^1 + (-3360:ℝ)*r^2*q^2 + (480:ℝ)*r^2*q^3 + (2250:ℝ)*r^3 + (-19620:ℝ)*r^3*q^1 + (25392:ℝ)*r^3*q^2 + (-8640:ℝ)*r^3*q^3 + (768:ℝ)*r^3*q^4 + (-1875:ℝ)*r^4 + (30930:ℝ)*r^4*q^1 + (-68096:ℝ)*r^4*q^2 + (41408:ℝ)*r^4*q^3 + (-8448:ℝ)*r^4*q^4 + (512:ℝ)*r^4*q^5

def p (n : ℕ) (r q : ℝ) : ℝ :=
  match n with
  | 0 => p0 r q
  | 1 => p1 r q
  | 2 => p2 r q
  | 3 => p3 r q
  | 4 => p4 r q
  | _ => 0

def first_mode (r q : ℝ) : ℝ := hankel3 (p0 r q) (p1 r q) (p2 r q) (p3 r q) (p4 r q)

def two_mode (r q z : ℝ) : ℝ := hankel3 (p0 r q + z*p0 r (4*q)) (p1 r q + z*p1 r (4*q)) (p2 r q + z*p2 r (4*q)) (p3 r q + z*p3 r (4*q)) (p4 r q + z*p4 r (4*q))

def H (r q : ℝ) : ℝ := (-4050:ℝ)*r^2 + (18900:ℝ)*r^2*q^1 + (-31320:ℝ)*r^2*q^2 + (22320:ℝ)*r^2*q^3 + (-6912:ℝ)*r^2*q^4 + (768:ℝ)*r^2*q^5 + (6750:ℝ)*r^3 + (-83700:ℝ)*r^3*q^1 + (212760:ℝ)*r^3*q^2 + (-200880:ℝ)*r^3*q^3 + (90432:ℝ)*r^3*q^4 + (-17664:ℝ)*r^3*q^5 + (1024:ℝ)*r^3*q^6 + (108000:ℝ)*r^4*q^1 + (-561600:ℝ)*r^4*q^2 + (731520:ℝ)*r^4*q^3 + (-430848:ℝ)*r^4*q^4 + (122880:ℝ)*r^4*q^5 + (-12288:ℝ)*r^4*q^6 + (-57600:ℝ)*r^5*q^1 + (645120:ℝ)*r^5*q^2 + (-1382400:ℝ)*r^5*q^3 + (958464:ℝ)*r^5*q^4 + (-339968:ℝ)*r^5*q^5 + (49152:ℝ)*r^5*q^6 + (860160:ℝ)*r^6*q^3 + (-737280:ℝ)*r^6*q^4 + (294912:ℝ)*r^6*q^5 + (-65536:ℝ)*r^6*q^6

def T1 (r q : ℝ) : ℝ := (-12150:ℝ)*r^2 + (113400:ℝ)*r^2*q^1 + (-320760:ℝ)*r^2*q^2 + (371520:ℝ)*r^2*q^3 + (-176256:ℝ)*r^2*q^4 + (27648:ℝ)*r^2*q^5 + (20250:ℝ)*r^3 + (-502200:ℝ)*r^3*q^1 + (2711880:ℝ)*r^3*q^2 + (-5287680:ℝ)*r^3*q^3 + (4565376:ℝ)*r^3*q^4 + (-1880064:ℝ)*r^3*q^5 + (270336:ℝ)*r^3*q^6 + (648000:ℝ)*r^4*q^1 + (-6804000:ℝ)*r^4*q^2 + (21582720:ℝ)*r^4*q^3 + (-27229824:ℝ)*r^4*q^4 + (16865280:ℝ)*r^4*q^5 + (-4958208:ℝ)*r^4*q^6 + (442368:ℝ)*r^4*q^7 + (-345600:ℝ)*r^5*q^1 + (11093760:ℝ)*r^5*q^2 + (-65318400:ℝ)*r^5*q^3 + (142394112:ℝ)*r^5*q^4 + (-147437568:ℝ)*r^5*q^5 + (83303424:ℝ)*r^5*q^6 + (-23777280:ℝ)*r^5*q^7 + (2654208:ℝ)*r^5*q^8 + (18063360:ℝ)*r^6*q^3 + (-120545280:ℝ)*r^6*q^4 + (198070272:ℝ)*r^6*q^5 + (-144850944:ℝ)*r^6*q^6 + (57065472:ℝ)*r^6*q^7 + (-10616832:ℝ)*r^6*q^8

def T2 (r q : ℝ) : ℝ := (-12150:ℝ)*r^2 + (170100:ℝ)*r^2*q^1 + (-790560:ℝ)*r^2*q^2 + (1486080:ℝ)*r^2*q^3 + (-1161216:ℝ)*r^2*q^4 + (294912:ℝ)*r^2*q^5 + (20250:ℝ)*r^3 + (-753300:ℝ)*r^3*q^1 + (5903280:ℝ)*r^3*q^2 + (-18817920:ℝ)*r^3*q^3 + (26459136:ℝ)*r^3*q^4 + (-16736256:ℝ)*r^3*q^5 + (4325376:ℝ)*r^3*q^6 + (972000:ℝ)*r^4*q^1 + (-15228000:ℝ)*r^4*q^2 + (80498880:ℝ)*r^4*q^3 + (-189195264:ℝ)*r^4*q^4 + (211415040:ℝ)*r^4*q^5 + (-119144448:ℝ)*r^4*q^6 + (28311552:ℝ)*r^4*q^7 + (-518400:ℝ)*r^5*q^1 + (20770560:ℝ)*r^5*q^2 + (-155520000:ℝ)*r^5*q^3 + (523660032:ℝ)*r^5*q^4 + (-819190272:ℝ)*r^5*q^5 + (636125184:ℝ)*r^5*q^6 + (-260997120:ℝ)*r^5*q^7 + (42467328:ℝ)*r^5*q^8 + (72253440:ℝ)*r^6*q^3 + (-424673280:ℝ)*r^6*q^4 + (1022312448:ℝ)*r^6*q^5 + (-1083408384:ℝ)*r^6*q^6 + (608698368:ℝ)*r^6*q^7 + (-169869312:ℝ)*r^6*q^8

def T3 (r q : ℝ) : ℝ := (-4050:ℝ)*r^2 + (75600:ℝ)*r^2*q^1 + (-501120:ℝ)*r^2*q^2 + (1428480:ℝ)*r^2*q^3 + (-1769472:ℝ)*r^2*q^4 + (786432:ℝ)*r^2*q^5 + (6750:ℝ)*r^3 + (-334800:ℝ)*r^3*q^1 + (3404160:ℝ)*r^3*q^2 + (-12856320:ℝ)*r^3*q^3 + (23150592:ℝ)*r^3*q^4 + (-18087936:ℝ)*r^3*q^5 + (4194304:ℝ)*r^3*q^6 + (432000:ℝ)*r^4*q^1 + (-8985600:ℝ)*r^4*q^2 + (46817280:ℝ)*r^4*q^3 + (-110297088:ℝ)*r^4*q^4 + (125829120:ℝ)*r^4*q^5 + (-50331648:ℝ)*r^4*q^6 + (-230400:ℝ)*r^5*q^1 + (10321920:ℝ)*r^5*q^2 + (-88473600:ℝ)*r^5*q^3 + (245366784:ℝ)*r^5*q^4 + (-348127232:ℝ)*r^5*q^5 + (201326592:ℝ)*r^5*q^6 + (55050240:ℝ)*r^6*q^3 + (-188743680:ℝ)*r^6*q^4 + (301989888:ℝ)*r^6*q^5 + (-268435456:ℝ)*r^6*q^6

def ray_polynomial (x y : ℝ) : ℝ := (203083/2:ℝ) + (84949:ℝ)*y^1 + (106349/4:ℝ)*y^2 + (15881/4:ℝ)*y^3 + (286:ℝ)*y^4 + (8:ℝ)*y^5 + (3592003:ℝ)*x^1 + (2354477:ℝ)*x^1*y^1 + (629503:ℝ)*x^1*y^2 + (85297:ℝ)*x^1*y^3 + (5828:ℝ)*x^1*y^4 + (160:ℝ)*x^1*y^5 + (79391036:ℝ)*x^2 + (47912884:ℝ)*x^2*y^1 + (11678876:ℝ)*x^2*y^2 + (1437284:ℝ)*x^2*y^3 + (89296:ℝ)*x^2*y^4 + (2240:ℝ)*x^2*y^5 + (944855664:ℝ)*x^3 + (610580368:ℝ)*x^3*y^1 + (162294416:ℝ)*x^3*y^2 + (22594864:ℝ)*x^3*y^3 + (1723456:ℝ)*x^3*y^4 + (67328:ℝ)*x^3*y^5 + (1024:ℝ)*x^3*y^6 + (5472147136:ℝ)*x^4 + (3789748160:ℝ)*x^4*y^1 + (1091020288:ℝ)*x^4*y^2 + (167028352:ℝ)*x^4*y^3 + (14329088:ℝ)*x^4*y^4 + (652288:ℝ)*x^4*y^5 + (12288:ℝ)*x^4*y^6 + (14774317568:ℝ)*x^5 + (10784022016:ℝ)*x^5*y^1 + (3285410816:ℝ)*x^5*y^2 + (534831104:ℝ)*x^5*y^3 + (49063936:ℝ)*x^5*y^4 + (2404352:ℝ)*x^5*y^5 + (49152:ℝ)*x^5*y^6 + (14951870464:ℝ)*x^6 + (11374596096:ℝ)*x^6*y^1 + (3618078720:ℝ)*x^6*y^2 + (616079360:ℝ)*x^6*y^3 + (59228160:ℝ)*x^6*y^4 + (3047424:ℝ)*x^6*y^5 + (65536:ℝ)*x^6*y^6

def dr0 (r q : ℝ) : ℝ := 0

def dq0 (r q : ℝ) : ℝ := (2:ℝ)

def dr1 (r q : ℝ) : ℝ := (-15:ℝ) + (30:ℝ)*q^1 + (-8:ℝ)*q^2

def dq1 (r q : ℝ) : ℝ := (30:ℝ)*r^1 + (-16:ℝ)*r^1*q^1

def dr2 (r q : ℝ) : ℝ := (15:ℝ) + (-30:ℝ)*q^1 + (8:ℝ)*q^2 + (-150:ℝ)*r^1 + (660:ℝ)*r^1*q^1 + (-448:ℝ)*r^1*q^2 + (64:ℝ)*r^1*q^3

def dq2 (r q : ℝ) : ℝ := (-30:ℝ)*r^1 + (16:ℝ)*r^1*q^1 + (330:ℝ)*r^2 + (-448:ℝ)*r^2*q^1 + (96:ℝ)*r^2*q^2

def dr3 (r q : ℝ) : ℝ := (-45:ℝ) + (90:ℝ)*q^1 + (-24:ℝ)*q^2 + (450:ℝ)*r^1 + (-1980:ℝ)*r^1*q^1 + (1344:ℝ)*r^1*q^2 + (-192:ℝ)*r^1*q^3 + (-1125:ℝ)*r^2 + (9810:ℝ)*r^2*q^1 + (-12696:ℝ)*r^2*q^2 + (4320:ℝ)*r^2*q^3 + (-384:ℝ)*r^2*q^4

def dq3 (r q : ℝ) : ℝ := (90:ℝ)*r^1 + (-48:ℝ)*r^1*q^1 + (-990:ℝ)*r^2 + (1344:ℝ)*r^2*q^1 + (-288:ℝ)*r^2*q^2 + (3270:ℝ)*r^3 + (-8464:ℝ)*r^3*q^1 + (4320:ℝ)*r^3*q^2 + (-512:ℝ)*r^3*q^3

theorem turan_hankel_identity : ∀ a b c d e : ℝ, (b*c-a*d)^2-(b^2-a*c)*(c^2-a*e) = -a*hankel3 a b c d e := by
  intro a b c d e
  simp [hankel3,Matrix.det_fin_three]
  ring

theorem mode_recurrence_0 : ∀ r q : ℝ, p1 r q = r*dr0 r q+4*r*q*dq0 r q+(5*r-4*r*q-0)*p0 r q := by
  intro r q
  unfold p1 dr0 dq0 p0
  ring

theorem mode_recurrence_1 : ∀ r q : ℝ, p2 r q = r*dr1 r q+4*r*q*dq1 r q+(5*r-4*r*q-2)*p1 r q := by
  intro r q
  unfold p2 dr1 dq1 p1
  ring

theorem mode_recurrence_2 : ∀ r q : ℝ, p3 r q = r*dr2 r q+4*r*q*dq2 r q+(5*r-4*r*q-4)*p2 r q := by
  intro r q
  unfold p3 dr2 dq2 p2
  ring

theorem mode_recurrence_3 : ∀ r q : ℝ, p4 r q = r*dr3 r q+4*r*q*dq3 r q+(5*r-4*r*q-6)*p3 r q := by
  intro r q
  unfold p4 dr3 dq3 p3
  ring

theorem first_mode_expansion : ∀ r q : ℝ, first_mode r q = H r q := by
  intro r q
  simp [first_mode,hankel3,Matrix.det_fin_three,p0,p1,p2,p3,p4,H]
  ring

theorem two_mode_interference : ∀ r q z : ℝ, two_mode r q z = H r q+z*T1 r q+z^2*T2 r q+z^3*T3 r q := by
  intro r q z
  simp [two_mode,hankel3,Matrix.det_fin_three,p0,p1,p2,p3,p4,H,T1,T2,T3]
  ring

theorem shifted_ray_expansion : ∀ x y : ℝ, -H (1/4+x) (17/2+y) = ray_polynomial x y := by
  intro x y
  unfold H ray_polynomial
  ring

theorem ray_first_mode_bound : ∀ r q : ℝ, 1/4 ≤ r → 17/2 ≤ q → first_mode r q ≤ -(203083/2:ℝ) := by
  intro r q hr hq
  rw [first_mode_expansion]
  let x := r-1/4
  let y := q-17/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have he := shifted_ray_expansion x y
  rw [show 1/4+x = r by dsimp [x];ring,show 17/2+y = q by dsimp [y];ring] at he
  have hp : (203083/2:ℝ) ≤ ray_polynomial x y := by
    have hv : 0 ≤ ray_polynomial x y - (203083/2:ℝ) := by
      rw [show ray_polynomial x y-(203083/2:ℝ) = (84949:ℝ)*y^1 + (106349/4:ℝ)*y^2 + (15881/4:ℝ)*y^3 + (286:ℝ)*y^4 + (8:ℝ)*y^5 + (3592003:ℝ)*x^1 + (2354477:ℝ)*x^1*y^1 + (629503:ℝ)*x^1*y^2 + (85297:ℝ)*x^1*y^3 + (5828:ℝ)*x^1*y^4 + (160:ℝ)*x^1*y^5 + (79391036:ℝ)*x^2 + (47912884:ℝ)*x^2*y^1 + (11678876:ℝ)*x^2*y^2 + (1437284:ℝ)*x^2*y^3 + (89296:ℝ)*x^2*y^4 + (2240:ℝ)*x^2*y^5 + (944855664:ℝ)*x^3 + (610580368:ℝ)*x^3*y^1 + (162294416:ℝ)*x^3*y^2 + (22594864:ℝ)*x^3*y^3 + (1723456:ℝ)*x^3*y^4 + (67328:ℝ)*x^3*y^5 + (1024:ℝ)*x^3*y^6 + (5472147136:ℝ)*x^4 + (3789748160:ℝ)*x^4*y^1 + (1091020288:ℝ)*x^4*y^2 + (167028352:ℝ)*x^4*y^3 + (14329088:ℝ)*x^4*y^4 + (652288:ℝ)*x^4*y^5 + (12288:ℝ)*x^4*y^6 + (14774317568:ℝ)*x^5 + (10784022016:ℝ)*x^5*y^1 + (3285410816:ℝ)*x^5*y^2 + (534831104:ℝ)*x^5*y^3 + (49063936:ℝ)*x^5*y^4 + (2404352:ℝ)*x^5*y^5 + (49152:ℝ)*x^5*y^6 + (14951870464:ℝ)*x^6 + (11374596096:ℝ)*x^6*y^1 + (3618078720:ℝ)*x^6*y^2 + (616079360:ℝ)*x^6*y^3 + (59228160:ℝ)*x^6*y^4 + (3047424:ℝ)*x^6*y^5 + (65536:ℝ)*x^6*y^6 by unfold ray_polynomial; ring]
      positivity
    linarith [hv]
  linarith [he,hp]

theorem ray_error_certificate : let u0 : ℚ := 20; let u1 : ℚ := 212; let u2 : ℚ := 10527/4; let u3 : ℚ := 298967/8; let u4 : ℚ := 38202921/64
    let v0 : ℚ := 1/240000000; let v1 : ℚ := 1/6500000; let v2 : ℚ := 1/175000; let v3 : ℚ := 1/4370; let v4 : ℚ := 1/104
    let E := fun (a b c va vb vc : ℚ) => va*(b+vb)*(c+vc)+a*vb*(c+vc)+a*b*vc
    E u0 u2 u4 v0 v2 v4+2*E u1 u2 u3 v1 v2 v3+E u0 u3 u3 v0 v3 v3+E u1 u1 u4 v1 v1 v4+E u2 u2 u2 v2 v2 v2 < 2000 := by
  norm_num


private theorem p0_dr (r q : ℝ) : HasDerivAt (fun x : ℝ => p0 x q) (dr0 r q) r := by
  have h := (((((hasDerivAt_id r).pow 0).const_mul (-3:ℝ)).mul_const (q^0)).add ((((hasDerivAt_id r).pow 0).const_mul (2:ℝ)).mul_const (q^1)))
  convert h using 1
  · funext x; simp [p0] <;> ring
  · norm_num [dr0] <;> ring

private theorem p0_dq (r q : ℝ) : HasDerivAt (fun x : ℝ => p0 r x) (dq0 r q) q := by
  have h := (((((hasDerivAt_id q).pow 0).const_mul (-3:ℝ)).mul_const (r^0)).add ((((hasDerivAt_id q).pow 1).const_mul (2:ℝ)).mul_const (r^0)))
  convert h using 1
  · funext x; simp [p0] <;> ring
  · norm_num [dq0] <;> ring

private theorem p1_dr (r q : ℝ) : HasDerivAt (fun x : ℝ => p1 x q) (dr1 r q) r := by
  have h := ((((((hasDerivAt_id r).pow 1).const_mul (-15:ℝ)).mul_const (q^0)).add ((((hasDerivAt_id r).pow 1).const_mul (30:ℝ)).mul_const (q^1))).add ((((hasDerivAt_id r).pow 1).const_mul (-8:ℝ)).mul_const (q^2)))
  convert h using 1
  · funext x; simp [p1] <;> ring
  · norm_num [dr1] <;> ring

private theorem p1_dq (r q : ℝ) : HasDerivAt (fun x : ℝ => p1 r x) (dq1 r q) q := by
  have h := ((((((hasDerivAt_id q).pow 0).const_mul (-15:ℝ)).mul_const (r^1)).add ((((hasDerivAt_id q).pow 1).const_mul (30:ℝ)).mul_const (r^1))).add ((((hasDerivAt_id q).pow 2).const_mul (-8:ℝ)).mul_const (r^1)))
  convert h using 1
  · funext x; simp [p1] <;> ring
  · norm_num [dq1] <;> ring

private theorem p2_dr (r q : ℝ) : HasDerivAt (fun x : ℝ => p2 x q) (dr2 r q) r := by
  have h := ((((((((((hasDerivAt_id r).pow 1).const_mul (15:ℝ)).mul_const (q^0)).add ((((hasDerivAt_id r).pow 1).const_mul (-30:ℝ)).mul_const (q^1))).add ((((hasDerivAt_id r).pow 1).const_mul (8:ℝ)).mul_const (q^2))).add ((((hasDerivAt_id r).pow 2).const_mul (-75:ℝ)).mul_const (q^0))).add ((((hasDerivAt_id r).pow 2).const_mul (330:ℝ)).mul_const (q^1))).add ((((hasDerivAt_id r).pow 2).const_mul (-224:ℝ)).mul_const (q^2))).add ((((hasDerivAt_id r).pow 2).const_mul (32:ℝ)).mul_const (q^3)))
  convert h using 1
  · funext x; simp [p2] <;> ring
  · norm_num [dr2] <;> ring

private theorem p2_dq (r q : ℝ) : HasDerivAt (fun x : ℝ => p2 r x) (dq2 r q) q := by
  have h := ((((((((((hasDerivAt_id q).pow 0).const_mul (15:ℝ)).mul_const (r^1)).add ((((hasDerivAt_id q).pow 1).const_mul (-30:ℝ)).mul_const (r^1))).add ((((hasDerivAt_id q).pow 2).const_mul (8:ℝ)).mul_const (r^1))).add ((((hasDerivAt_id q).pow 0).const_mul (-75:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 1).const_mul (330:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 2).const_mul (-224:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 3).const_mul (32:ℝ)).mul_const (r^2)))
  convert h using 1
  · funext x; simp [p2] <;> ring
  · norm_num [dq2] <;> ring

private theorem p3_dr (r q : ℝ) : HasDerivAt (fun x : ℝ => p3 x q) (dr3 r q) r := by
  have h := (((((((((((((((hasDerivAt_id r).pow 1).const_mul (-45:ℝ)).mul_const (q^0)).add ((((hasDerivAt_id r).pow 1).const_mul (90:ℝ)).mul_const (q^1))).add ((((hasDerivAt_id r).pow 1).const_mul (-24:ℝ)).mul_const (q^2))).add ((((hasDerivAt_id r).pow 2).const_mul (225:ℝ)).mul_const (q^0))).add ((((hasDerivAt_id r).pow 2).const_mul (-990:ℝ)).mul_const (q^1))).add ((((hasDerivAt_id r).pow 2).const_mul (672:ℝ)).mul_const (q^2))).add ((((hasDerivAt_id r).pow 2).const_mul (-96:ℝ)).mul_const (q^3))).add ((((hasDerivAt_id r).pow 3).const_mul (-375:ℝ)).mul_const (q^0))).add ((((hasDerivAt_id r).pow 3).const_mul (3270:ℝ)).mul_const (q^1))).add ((((hasDerivAt_id r).pow 3).const_mul (-4232:ℝ)).mul_const (q^2))).add ((((hasDerivAt_id r).pow 3).const_mul (1440:ℝ)).mul_const (q^3))).add ((((hasDerivAt_id r).pow 3).const_mul (-128:ℝ)).mul_const (q^4)))
  convert h using 1
  · funext x; simp [p3] <;> ring
  · norm_num [dr3] <;> ring

private theorem p3_dq (r q : ℝ) : HasDerivAt (fun x : ℝ => p3 r x) (dq3 r q) q := by
  have h := (((((((((((((((hasDerivAt_id q).pow 0).const_mul (-45:ℝ)).mul_const (r^1)).add ((((hasDerivAt_id q).pow 1).const_mul (90:ℝ)).mul_const (r^1))).add ((((hasDerivAt_id q).pow 2).const_mul (-24:ℝ)).mul_const (r^1))).add ((((hasDerivAt_id q).pow 0).const_mul (225:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 1).const_mul (-990:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 2).const_mul (672:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 3).const_mul (-96:ℝ)).mul_const (r^2))).add ((((hasDerivAt_id q).pow 0).const_mul (-375:ℝ)).mul_const (r^3))).add ((((hasDerivAt_id q).pow 1).const_mul (3270:ℝ)).mul_const (r^3))).add ((((hasDerivAt_id q).pow 2).const_mul (-4232:ℝ)).mul_const (r^3))).add ((((hasDerivAt_id q).pow 3).const_mul (1440:ℝ)).mul_const (r^3))).add ((((hasDerivAt_id q).pow 4).const_mul (-128:ℝ)).mul_const (r^3)))
  convert h using 1
  · funext x; simp [p3] <;> ring
  · norm_num [dq3] <;> ring


open ThetaLevelNine.Analysis Polynomial in
private theorem step_Xpow (j : ℕ) : step 1 (X^(j+1):ℝ[X]) =
    C (4*(j:ℝ)+5)*X^(j+1)-C 4*X^(j+2) := by
  rw [step,Polynomial.derivative_X_pow_succ]
  simp [Polynomial.C_add,Polynomial.C_mul,Polynomial.C_ofNat,Polynomial.C_eq_natCast,pow_succ]
  ring

open ThetaLevelNine.Analysis Polynomial in
private theorem series_step_Xpow (j : ℕ) (r : ℝ) :
    series 1 (step 1 (X^(j+1):ℝ[X])) r =
      (4*(j:ℝ)+5)*series 1 (X^(j+1)) r-4*series 1 (X^(j+2)) r := by
  rw [step_Xpow,series_sub,series_C_mul,series_C_mul]

open ThetaLevelNine.Analysis Polynomial in
private theorem series_step_X (r : ℝ) : series 1 (step 1 X) r = 5*series 1 X r-4*series 1 (X^2) r := by
  simpa using series_step_Xpow 0 r

open ThetaLevelNine.Analysis Polynomial in
private theorem modeTerm_deriv (i j : ℕ) (c r : ℝ) :
  HasDerivAt (fun r => c*r^i*series 1 (X^(j+1):ℝ[X]) r)
  (c*(i:ℝ)*r^(i-1)*series 1 (X^(j+1)) r + c*r^i*series 1 (step 1 (X^(j+1))) r) r := by
  convert (((hasDerivAt_id r).pow i).const_mul c).mul (series_deriv 1 (X^(j+1)) r) using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq,mul_one]
    ring

open ThetaLevelNine.Analysis Polynomial in
private def fm0 (r : ℝ) : ℝ := (-3:ℝ)*r^0*series 1 (X^1:ℝ[X]) r + (2:ℝ)*r^0*series 1 (X^2:ℝ[X]) r

open ThetaLevelNine.Analysis Polynomial in
private def fm1 (r : ℝ) : ℝ := (-15:ℝ)*r^1*series 1 (X^1:ℝ[X]) r + (30:ℝ)*r^1*series 1 (X^2:ℝ[X]) r + (-8:ℝ)*r^1*series 1 (X^3:ℝ[X]) r

open ThetaLevelNine.Analysis Polynomial in
private def fm2 (r : ℝ) : ℝ := (15:ℝ)*r^1*series 1 (X^1:ℝ[X]) r + (-30:ℝ)*r^1*series 1 (X^2:ℝ[X]) r + (8:ℝ)*r^1*series 1 (X^3:ℝ[X]) r + (-75:ℝ)*r^2*series 1 (X^1:ℝ[X]) r + (330:ℝ)*r^2*series 1 (X^2:ℝ[X]) r + (-224:ℝ)*r^2*series 1 (X^3:ℝ[X]) r + (32:ℝ)*r^2*series 1 (X^4:ℝ[X]) r

open ThetaLevelNine.Analysis Polynomial in
private def fm3 (r : ℝ) : ℝ := (-45:ℝ)*r^1*series 1 (X^1:ℝ[X]) r + (90:ℝ)*r^1*series 1 (X^2:ℝ[X]) r + (-24:ℝ)*r^1*series 1 (X^3:ℝ[X]) r + (225:ℝ)*r^2*series 1 (X^1:ℝ[X]) r + (-990:ℝ)*r^2*series 1 (X^2:ℝ[X]) r + (672:ℝ)*r^2*series 1 (X^3:ℝ[X]) r + (-96:ℝ)*r^2*series 1 (X^4:ℝ[X]) r + (-375:ℝ)*r^3*series 1 (X^1:ℝ[X]) r + (3270:ℝ)*r^3*series 1 (X^2:ℝ[X]) r + (-4232:ℝ)*r^3*series 1 (X^3:ℝ[X]) r + (1440:ℝ)*r^3*series 1 (X^4:ℝ[X]) r + (-128:ℝ)*r^3*series 1 (X^5:ℝ[X]) r

open ThetaLevelNine.Analysis Polynomial in
private def fm4 (r : ℝ) : ℝ := (225:ℝ)*r^1*series 1 (X^1:ℝ[X]) r + (-450:ℝ)*r^1*series 1 (X^2:ℝ[X]) r + (120:ℝ)*r^1*series 1 (X^3:ℝ[X]) r + (-1125:ℝ)*r^2*series 1 (X^1:ℝ[X]) r + (4950:ℝ)*r^2*series 1 (X^2:ℝ[X]) r + (-3360:ℝ)*r^2*series 1 (X^3:ℝ[X]) r + (480:ℝ)*r^2*series 1 (X^4:ℝ[X]) r + (2250:ℝ)*r^3*series 1 (X^1:ℝ[X]) r + (-19620:ℝ)*r^3*series 1 (X^2:ℝ[X]) r + (25392:ℝ)*r^3*series 1 (X^3:ℝ[X]) r + (-8640:ℝ)*r^3*series 1 (X^4:ℝ[X]) r + (768:ℝ)*r^3*series 1 (X^5:ℝ[X]) r + (-1875:ℝ)*r^4*series 1 (X^1:ℝ[X]) r + (30930:ℝ)*r^4*series 1 (X^2:ℝ[X]) r + (-68096:ℝ)*r^4*series 1 (X^3:ℝ[X]) r + (41408:ℝ)*r^4*series 1 (X^4:ℝ[X]) r + (-8448:ℝ)*r^4*series 1 (X^5:ℝ[X]) r + (512:ℝ)*r^4*series 1 (X^6:ℝ[X]) r

open ThetaLevelNine.Analysis Polynomial in
private theorem fm0_deriv (r : ℝ) : HasDerivAt fm0 (((-3:ℝ)*(0:ℝ)*r^(0-1:ℕ)*series 1 (X^1:ℝ[X]) r+(-3:ℝ)*r^0*series 1 (step 1 (X^1)) r) + ((2:ℝ)*(0:ℝ)*r^(0-1:ℕ)*series 1 (X^2:ℝ[X]) r+(2:ℝ)*r^0*series 1 (step 1 (X^2)) r)) r := by
  have h := ((modeTerm_deriv 0 0 (-3:ℝ) r).add (modeTerm_deriv 0 1 (2:ℝ) r))
  convert h using 1
  · rfl
  · norm_num

open ThetaLevelNine.Analysis Polynomial in
private theorem fm0_rec (r : ℝ) : r*deriv fm0 r - 2*(0:ℝ)*fm0 r = fm1 r := by
  rw [(fm0_deriv r).deriv]
  simp [series_step_Xpow,series_step_X,fm0,fm1]
  ring

open ThetaLevelNine.Analysis Polynomial in
private theorem fm1_deriv (r : ℝ) : HasDerivAt fm1 (((-15:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^1:ℝ[X]) r+(-15:ℝ)*r^1*series 1 (step 1 (X^1)) r) + ((30:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^2:ℝ[X]) r+(30:ℝ)*r^1*series 1 (step 1 (X^2)) r) + ((-8:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^3:ℝ[X]) r+(-8:ℝ)*r^1*series 1 (step 1 (X^3)) r)) r := by
  have h := (((modeTerm_deriv 1 0 (-15:ℝ) r).add (modeTerm_deriv 1 1 (30:ℝ) r)).add (modeTerm_deriv 1 2 (-8:ℝ) r))
  convert h using 1
  · rfl
  · norm_num

open ThetaLevelNine.Analysis Polynomial in
private theorem fm1_rec (r : ℝ) : r*deriv fm1 r - 2*(1:ℝ)*fm1 r = fm2 r := by
  rw [(fm1_deriv r).deriv]
  simp [series_step_Xpow,series_step_X,fm1,fm2]
  ring

open ThetaLevelNine.Analysis Polynomial in
private theorem fm2_deriv (r : ℝ) : HasDerivAt fm2 (((15:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^1:ℝ[X]) r+(15:ℝ)*r^1*series 1 (step 1 (X^1)) r) + ((-30:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^2:ℝ[X]) r+(-30:ℝ)*r^1*series 1 (step 1 (X^2)) r) + ((8:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^3:ℝ[X]) r+(8:ℝ)*r^1*series 1 (step 1 (X^3)) r) + ((-75:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^1:ℝ[X]) r+(-75:ℝ)*r^2*series 1 (step 1 (X^1)) r) + ((330:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^2:ℝ[X]) r+(330:ℝ)*r^2*series 1 (step 1 (X^2)) r) + ((-224:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^3:ℝ[X]) r+(-224:ℝ)*r^2*series 1 (step 1 (X^3)) r) + ((32:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^4:ℝ[X]) r+(32:ℝ)*r^2*series 1 (step 1 (X^4)) r)) r := by
  have h := (((((((modeTerm_deriv 1 0 (15:ℝ) r).add (modeTerm_deriv 1 1 (-30:ℝ) r)).add (modeTerm_deriv 1 2 (8:ℝ) r)).add (modeTerm_deriv 2 0 (-75:ℝ) r)).add (modeTerm_deriv 2 1 (330:ℝ) r)).add (modeTerm_deriv 2 2 (-224:ℝ) r)).add (modeTerm_deriv 2 3 (32:ℝ) r))
  convert h using 1
  · rfl
  · norm_num

open ThetaLevelNine.Analysis Polynomial in
private theorem fm2_rec (r : ℝ) : r*deriv fm2 r - 2*(2:ℝ)*fm2 r = fm3 r := by
  rw [(fm2_deriv r).deriv]
  simp [series_step_Xpow,series_step_X,fm2,fm3]
  ring

open ThetaLevelNine.Analysis Polynomial in
private theorem fm3_deriv (r : ℝ) : HasDerivAt fm3 (((-45:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^1:ℝ[X]) r+(-45:ℝ)*r^1*series 1 (step 1 (X^1)) r) + ((90:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^2:ℝ[X]) r+(90:ℝ)*r^1*series 1 (step 1 (X^2)) r) + ((-24:ℝ)*(1:ℝ)*r^(1-1:ℕ)*series 1 (X^3:ℝ[X]) r+(-24:ℝ)*r^1*series 1 (step 1 (X^3)) r) + ((225:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^1:ℝ[X]) r+(225:ℝ)*r^2*series 1 (step 1 (X^1)) r) + ((-990:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^2:ℝ[X]) r+(-990:ℝ)*r^2*series 1 (step 1 (X^2)) r) + ((672:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^3:ℝ[X]) r+(672:ℝ)*r^2*series 1 (step 1 (X^3)) r) + ((-96:ℝ)*(2:ℝ)*r^(2-1:ℕ)*series 1 (X^4:ℝ[X]) r+(-96:ℝ)*r^2*series 1 (step 1 (X^4)) r) + ((-375:ℝ)*(3:ℝ)*r^(3-1:ℕ)*series 1 (X^1:ℝ[X]) r+(-375:ℝ)*r^3*series 1 (step 1 (X^1)) r) + ((3270:ℝ)*(3:ℝ)*r^(3-1:ℕ)*series 1 (X^2:ℝ[X]) r+(3270:ℝ)*r^3*series 1 (step 1 (X^2)) r) + ((-4232:ℝ)*(3:ℝ)*r^(3-1:ℕ)*series 1 (X^3:ℝ[X]) r+(-4232:ℝ)*r^3*series 1 (step 1 (X^3)) r) + ((1440:ℝ)*(3:ℝ)*r^(3-1:ℕ)*series 1 (X^4:ℝ[X]) r+(1440:ℝ)*r^3*series 1 (step 1 (X^4)) r) + ((-128:ℝ)*(3:ℝ)*r^(3-1:ℕ)*series 1 (X^5:ℝ[X]) r+(-128:ℝ)*r^3*series 1 (step 1 (X^5)) r)) r := by
  have h := ((((((((((((modeTerm_deriv 1 0 (-45:ℝ) r).add (modeTerm_deriv 1 1 (90:ℝ) r)).add (modeTerm_deriv 1 2 (-24:ℝ) r)).add (modeTerm_deriv 2 0 (225:ℝ) r)).add (modeTerm_deriv 2 1 (-990:ℝ) r)).add (modeTerm_deriv 2 2 (672:ℝ) r)).add (modeTerm_deriv 2 3 (-96:ℝ) r)).add (modeTerm_deriv 3 0 (-375:ℝ) r)).add (modeTerm_deriv 3 1 (3270:ℝ) r)).add (modeTerm_deriv 3 2 (-4232:ℝ) r)).add (modeTerm_deriv 3 3 (1440:ℝ) r)).add (modeTerm_deriv 3 4 (-128:ℝ) r))
  convert h using 1
  · rfl
  · norm_num

open ThetaLevelNine.Analysis Polynomial in
private theorem fm3_rec (r : ℝ) : r*deriv fm3 r - 2*(3:ℝ)*fm3 r = fm4 r := by
  rw [(fm3_deriv r).deriv]
  simp [series_step_Xpow,series_step_X,fm3,fm4]
  ring

open ThetaLevelNine.Analysis Polynomial in
private theorem fm0_phi : fm0 = phi := by
  funext r
  rw [phi_eq_series]
  unfold fm0
  have he : X*(C 2*X-C 3:ℝ[X]) = C 2*X^2-C 3*X^1 := by ring
  rw [he,series_sub,series_C_mul,series_C_mul]
  ring

open ThetaLevelNine.Analysis in
private theorem frame1_eq : frame phi 1 = fm1 := by
  funext r
  rw [frame,frame,← fm0_phi]
  simpa using fm0_rec r
open ThetaLevelNine.Analysis in
private theorem frame2_eq : frame phi 2 = fm2 := by
  funext r
  rw [frame,frame1_eq]
  simpa using fm1_rec r
open ThetaLevelNine.Analysis in
private theorem frame3_eq : frame phi 3 = fm3 := by
  funext r
  rw [frame,frame2_eq]
  simpa using fm2_rec r
open ThetaLevelNine.Analysis in
private theorem frame4_eq : frame phi 4 = fm4 := by
  funext r
  rw [frame,frame3_eq]
  simpa using fm3_rec r


theorem hankel_scaling (a b c d e z : ℝ) (hz : z ≠ 0) :
    hankel3 a (b/z) (c/z^2) (d/z^3) (e/z^4) = hankel3 a b c d e / z^6 := by
  simp [hankel3,Matrix.det_fin_three]
  field_simp [hz] <;> ring

open ThetaLevelNine.Analysis in
def S (t : ℝ) : ℝ := phi (sqrt t)

def D3 (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  hankel3 (g t) (iteratedDeriv 1 g t) (iteratedDeriv 2 g t) (iteratedDeriv 3 g t) (iteratedDeriv 4 g t)

open ThetaLevelNine.Analysis in
theorem theta_hankel_reduction {t : ℝ} (ht : 0<t) : D3 S t =
    hankel3 (frame phi 0 (sqrt t)) (frame phi 1 (sqrt t)) (frame phi 2 (sqrt t))
      (frame phi 3 (sqrt t)) (frame phi 4 (sqrt t)) / (2*t)^6 := by
  unfold D3 S
  rw [sqrt_frame_formula phi phi_contDiff 1 ht, sqrt_frame_formula phi phi_contDiff 2 ht,
      sqrt_frame_formula phi phi_contDiff 3 ht, sqrt_frame_formula phi phi_contDiff 4 ht]
  unfold frameScaled
  simp only [pow_one]
  -- Only `frame 0` is definitionally unfolded in the first slot.
  change hankel3 (frame phi 0 (sqrt t)) (frame phi 1 (sqrt t)/(2*t)) (frame phi 2 (sqrt t)/(2*t)^2)
    (frame phi 3 (sqrt t)/(2*t)^3) (frame phi 4 (sqrt t)/(2*t)^4) = _
  exact hankel_scaling _ _ _ _ _ _ (by positivity)

open ThetaLevelNine.Analysis Polynomial in
private theorem series_add (a : ℝ) (P R : ℝ[X]) (u : ℝ) : series a (P+R) u = series a P u+series a R u := by
  unfold series
  rw [← (mode_summable a P u).tsum_add (mode_summable a R u)]
  apply tsum_congr
  intro n
  simp [mode,mul_add]

open ThetaLevelNine.Analysis Polynomial in
private def pol0 (r : ℝ) : ℝ[X] := C ((-3:ℝ)*r^0)*X^1 + C ((2:ℝ)*r^0)*X^2
open Polynomial in
private theorem pol0_eval (r x : ℝ) : (pol0 r).eval x = x*p0 r x := by
  simp [pol0,p0]
  ring
open ThetaLevelNine.Analysis in
private theorem fm0_series (r : ℝ) : fm0 r = series 1 (pol0 r) r := by
  simp only [fm0,pol0,series_add,series_C_mul]

open ThetaLevelNine.Analysis Polynomial in
private def pol1 (r : ℝ) : ℝ[X] := C ((-15:ℝ)*r^1)*X^1 + C ((30:ℝ)*r^1)*X^2 + C ((-8:ℝ)*r^1)*X^3
open Polynomial in
private theorem pol1_eval (r x : ℝ) : (pol1 r).eval x = x*p1 r x := by
  simp [pol1,p1]
  ring
open ThetaLevelNine.Analysis in
private theorem fm1_series (r : ℝ) : fm1 r = series 1 (pol1 r) r := by
  simp only [fm1,pol1,series_add,series_C_mul]

open ThetaLevelNine.Analysis Polynomial in
private def pol2 (r : ℝ) : ℝ[X] := C ((15:ℝ)*r^1)*X^1 + C ((-30:ℝ)*r^1)*X^2 + C ((8:ℝ)*r^1)*X^3 + C ((-75:ℝ)*r^2)*X^1 + C ((330:ℝ)*r^2)*X^2 + C ((-224:ℝ)*r^2)*X^3 + C ((32:ℝ)*r^2)*X^4
open Polynomial in
private theorem pol2_eval (r x : ℝ) : (pol2 r).eval x = x*p2 r x := by
  simp [pol2,p2]
  ring
open ThetaLevelNine.Analysis in
private theorem fm2_series (r : ℝ) : fm2 r = series 1 (pol2 r) r := by
  simp only [fm2,pol2,series_add,series_C_mul]

open ThetaLevelNine.Analysis Polynomial in
private def pol3 (r : ℝ) : ℝ[X] := C ((-45:ℝ)*r^1)*X^1 + C ((90:ℝ)*r^1)*X^2 + C ((-24:ℝ)*r^1)*X^3 + C ((225:ℝ)*r^2)*X^1 + C ((-990:ℝ)*r^2)*X^2 + C ((672:ℝ)*r^2)*X^3 + C ((-96:ℝ)*r^2)*X^4 + C ((-375:ℝ)*r^3)*X^1 + C ((3270:ℝ)*r^3)*X^2 + C ((-4232:ℝ)*r^3)*X^3 + C ((1440:ℝ)*r^3)*X^4 + C ((-128:ℝ)*r^3)*X^5
open Polynomial in
private theorem pol3_eval (r x : ℝ) : (pol3 r).eval x = x*p3 r x := by
  simp [pol3,p3]
  ring
open ThetaLevelNine.Analysis in
private theorem fm3_series (r : ℝ) : fm3 r = series 1 (pol3 r) r := by
  simp only [fm3,pol3,series_add,series_C_mul]

open ThetaLevelNine.Analysis Polynomial in
private def pol4 (r : ℝ) : ℝ[X] := C ((225:ℝ)*r^1)*X^1 + C ((-450:ℝ)*r^1)*X^2 + C ((120:ℝ)*r^1)*X^3 + C ((-1125:ℝ)*r^2)*X^1 + C ((4950:ℝ)*r^2)*X^2 + C ((-3360:ℝ)*r^2)*X^3 + C ((480:ℝ)*r^2)*X^4 + C ((2250:ℝ)*r^3)*X^1 + C ((-19620:ℝ)*r^3)*X^2 + C ((25392:ℝ)*r^3)*X^3 + C ((-8640:ℝ)*r^3)*X^4 + C ((768:ℝ)*r^3)*X^5 + C ((-1875:ℝ)*r^4)*X^1 + C ((30930:ℝ)*r^4)*X^2 + C ((-68096:ℝ)*r^4)*X^3 + C ((41408:ℝ)*r^4)*X^4 + C ((-8448:ℝ)*r^4)*X^5 + C ((512:ℝ)*r^4)*X^6
open Polynomial in
private theorem pol4_eval (r x : ℝ) : (pol4 r).eval x = x*p4 r x := by
  simp [pol4,p4]
  ring
open ThetaLevelNine.Analysis in
private theorem fm4_series (r : ℝ) : fm4 r = series 1 (pol4 r) r := by
  simp only [fm4,pol4,series_add,series_C_mul]

open ThetaLevelNine.Analysis Polynomial in
private theorem series_mode_factor (r : ℝ) (P : ℝ[X]) (f : ℝ → ℝ) (hf : ∀ x, P.eval x=x*f x) :
    series 1 P r = (Real.pi*exp (5*r-q 1 r)) * ∑' n : ℕ,
      ((n+1:ℕ):ℝ)^2 * exp (-(((n+1:ℕ):ℝ)^2-1)*q 1 r) * f (((n+1:ℕ):ℝ)^2*q 1 r) := by
  unfold series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  let m : ℝ := ((n+1:ℕ):ℝ)
  have hq : q (n+1) r = m^2*q 1 r := by simp [m,q]; ring
  rw [mode,hf,hq]
  simp only [one_mul]
  change exp (r-m^2*q 1 r)*(m^2*q 1 r*f (m^2*q 1 r)) =
    Real.pi*exp (5*r-q 1 r)*(m^2*exp (-(m^2-1)*q 1 r)*f (m^2*q 1 r))
  have h1 : q 1 r = Real.pi*exp (4*r) := by simp [q]
  calc
    _ = Real.pi*m^2*f (m^2*q 1 r)*(exp (r-m^2*q 1 r)*exp (4*r)) := by
      have he : exp (r-m^2*q 1 r)*(m^2*q 1 r*f (m^2*q 1 r)) =
          q 1 r*(m^2*f (m^2*q 1 r)*exp (r-m^2*q 1 r)) := by ring
      rw [he]
      conv_lhs => lhs; rw [h1]
      ring
    _ = Real.pi*m^2*f (m^2*q 1 r)*exp (5*r-q 1 r+ -(m^2-1)*q 1 r) := by
      rw [← exp_add]
      congr 1
      ring
    _ = _ := by rw [exp_add]; ring

open ThetaLevelNine.Analysis in
def normalization (r : ℝ) : ℝ := Real.pi*exp (5*r-q 1 r)

open ThetaLevelNine.Analysis in
def normalizedMode (j : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)^2 * exp (-(((n+1:ℕ):ℝ)^2-1)*q 1 r) *
    p j r (((n+1:ℕ):ℝ)^2*q 1 r)

def A (j : ℕ) (r : ℝ) : ℝ := ∑' n : ℕ, normalizedMode j r n

theorem normalization_pos (r : ℝ) : 0 < normalization r := by
  unfold normalization
  positivity

open ThetaLevelNine.Analysis in
theorem frame_normalized_0 (r : ℝ) : frame phi 0 r = normalization r * A 0 r := by
  rw [frame, ← fm0_phi, fm0_series]
  exact series_mode_factor r (pol0 r) (p0 r) (pol0_eval r)

open ThetaLevelNine.Analysis in
theorem frame_normalized_1 (r : ℝ) : frame phi 1 r = normalization r * A 1 r := by
  rw [frame1_eq, fm1_series]
  exact series_mode_factor r (pol1 r) (p1 r) (pol1_eval r)

open ThetaLevelNine.Analysis in
theorem frame_normalized_2 (r : ℝ) : frame phi 2 r = normalization r * A 2 r := by
  rw [frame2_eq, fm2_series]
  exact series_mode_factor r (pol2 r) (p2 r) (pol2_eval r)

open ThetaLevelNine.Analysis in
theorem frame_normalized_3 (r : ℝ) : frame phi 3 r = normalization r * A 3 r := by
  rw [frame3_eq, fm3_series]
  exact series_mode_factor r (pol3 r) (p3 r) (pol3_eval r)

open ThetaLevelNine.Analysis in
theorem frame_normalized_4 (r : ℝ) : frame phi 4 r = normalization r * A 4 r := by
  rw [frame4_eq, fm4_series]
  exact series_mode_factor r (pol4 r) (p4 r) (pol4_eval r)

theorem hankel_uniform_scale (a b c d e z : ℝ) :
    hankel3 (z*a) (z*b) (z*c) (z*d) (z*e) = z^3*hankel3 a b c d e := by
  simp [hankel3, Matrix.det_fin_three]
  ring

theorem theta_normalized_hankel {t : ℝ} (ht : 0<t) :
    D3 S t = normalization (sqrt t)^3 *
      hankel3 (A 0 (sqrt t)) (A 1 (sqrt t)) (A 2 (sqrt t))
      (A 3 (sqrt t)) (A 4 (sqrt t)) / (2*t)^6 := by
  rw [theta_hankel_reduction ht, frame_normalized_0, frame_normalized_1,
    frame_normalized_2, frame_normalized_3, frame_normalized_4, hankel_uniform_scale]

theorem theta_normalized_sign {t : ℝ} (ht : 0<t)
    (h : hankel3 (A 0 (sqrt t)) (A 1 (sqrt t)) (A 2 (sqrt t))
      (A 3 (sqrt t)) (A 4 (sqrt t)) < 0) : D3 S t < 0 := by
  rw [theta_normalized_hankel ht]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (normalization_pos _) _) h) (by positivity)

open ThetaLevelNine.Analysis Polynomial in
private theorem mode_normalized_term (r : ℝ) (P : ℝ[X]) (f : ℝ → ℝ)
    (hf : ∀ x, P.eval x = x*f x) (n : ℕ) :
    mode 1 P (n+1) r = normalization r *
      (((n+1:ℕ):ℝ)^2 * exp (-(((n+1:ℕ):ℝ)^2-1)*q 1 r) *
        f (((n+1:ℕ):ℝ)^2*q 1 r)) := by
  let m : ℝ := ((n+1:ℕ):ℝ)
  have hq : q (n+1) r = m^2*q 1 r := by simp [m,q]; ring
  rw [mode,hf,hq]
  simp only [one_mul, normalization]
  change exp (r-m^2*q 1 r)*(m^2*q 1 r*f (m^2*q 1 r)) =
    Real.pi*exp (5*r-q 1 r)*(m^2*exp (-(m^2-1)*q 1 r)*f (m^2*q 1 r))
  have h1 : q 1 r = Real.pi*exp (4*r) := by simp [q]
  calc
    _ = Real.pi*m^2*f (m^2*q 1 r)*(exp (r-m^2*q 1 r)*exp (4*r)) := by
      have he : exp (r-m^2*q 1 r)*(m^2*q 1 r*f (m^2*q 1 r)) =
          q 1 r*(m^2*f (m^2*q 1 r)*exp (r-m^2*q 1 r)) := by ring
      rw [he]
      conv_lhs => lhs; rw [h1]
      ring
    _ = Real.pi*m^2*f (m^2*q 1 r)*exp (5*r-q 1 r+ -(m^2-1)*q 1 r) := by
      rw [← exp_add]
      congr 1
      ring
    _ = _ := by rw [exp_add]; ring

open ThetaLevelNine.Analysis Polynomial in
private theorem normalized_summable_of_polynomial (r : ℝ) (P : ℝ[X]) (f : ℝ → ℝ)
    (hf : ∀ x, P.eval x = x*f x) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^2 * exp (-(((n+1:ℕ):ℝ)^2-1)*q 1 r) *
        f (((n+1:ℕ):ℝ)^2*q 1 r)) := by
  have h := mode_summable 1 P r
  have h' := h.mul_left (normalization r)⁻¹
  convert h' using 1
  funext n
  rw [mode_normalized_term r P f hf n]
  field_simp [ne_of_gt (normalization_pos r)]

theorem normalized_summable_0 (r : ℝ) : Summable (normalizedMode 0 r) := by
  exact normalized_summable_of_polynomial r (pol0 r) (p0 r) (pol0_eval r)

theorem normalized_summable_1 (r : ℝ) : Summable (normalizedMode 1 r) := by
  exact normalized_summable_of_polynomial r (pol1 r) (p1 r) (pol1_eval r)

theorem normalized_summable_2 (r : ℝ) : Summable (normalizedMode 2 r) := by
  exact normalized_summable_of_polynomial r (pol2 r) (p2 r) (pol2_eval r)

theorem normalized_summable_3 (r : ℝ) : Summable (normalizedMode 3 r) := by
  exact normalized_summable_of_polynomial r (pol3 r) (p3 r) (pol3_eval r)

theorem normalized_summable_4 (r : ℝ) : Summable (normalizedMode 4 r) := by
  exact normalized_summable_of_polynomial r (pol4 r) (p4 r) (pol4_eval r)

theorem normalized_summable (j : ℕ) (r : ℝ) : Summable (normalizedMode j r) := by
  rcases j with _ | _ | _ | _ | _ | j
  · exact normalized_summable_0 r
  · exact normalized_summable_1 r
  · exact normalized_summable_2 r
  · exact normalized_summable_3 r
  · exact normalized_summable_4 r
  · have hzero : normalizedMode (j+5) r = (fun _ : ℕ => (0:ℝ)) := by
      funext n
      unfold normalizedMode
      rw [show p (j+5) r (((n+1:ℕ):ℝ)^2*ThetaLevelNine.Analysis.q 1 r) = 0 by rfl]
      ring
    change Summable (normalizedMode (j+5) r)
    rw [hzero]
    exact summable_zero

open ThetaLevelNine.Analysis in
theorem normalized_first_mode (j : ℕ) (r : ℝ) :
    A j r = p j r (q 1 r) + ∑' n : ℕ, normalizedMode j r (n+1) := by
  unfold A
  rw [← (normalized_summable j r).sum_add_tsum_nat_add 1]
  simp [normalizedMode]

end
end ThetaConcavity
