module
public import TuranAnalysis
public import CompactProof
@[expose] public section
namespace ThetaConcavity
open Real Finset ThetaConcavity.Compact ThetaConcavity.ComplexAnalysis ThetaConcavity.Taylor
open ThetaConcavity.Interval
noncomputable section

theorem pair_error (a b a' b' A B ea eb : ℝ)
    (ha : |a|≤A) (hb : |b|≤B) (ha' : |a'|≤A) (hb' : |b'|≤B)
    (hea : |a-a'|≤ea) (heb : |b-b'|≤eb) :
    |a*b-a'*b'|≤ea*B+A*eb := by
  simpa using triple_error a b 1 a' b' 1 A B 1 ea eb 0 ha hb (by norm_num) ha' hb' (by norm_num) hea heb (by norm_num)

def turanNegCoeffs : List ℤ := iadd (conv coeff0 coeff2) (iscale (-1) (conv coeff1 coeff1))

theorem turan_compact_numeric : ∀ k : Fin 37,
    rationalBernstein 36 turanNegCoeffs ((scale:ℚ)^2) k ≤ -15 := by decide +kernel

theorem turan_compact_poly_upper (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    approximant 0 x*approximant 2 x-(approximant 1 x)^2≤-15 := by
  have hc : ∀ k∈range (36+1), bernsteinCoeff 36 (fun j => (rationalCoeff turanNegCoeffs ((scale:ℚ)^2) j:ℝ)) k≤-15 := by
    intro k hk
    rw [← rationalBernstein_cast]
    exact_mod_cast turan_compact_numeric ⟨k,mem_range.mp hk⟩
  have h := bernstein_polynomial_upper 36
    (fun j => (rationalCoeff turanNegCoeffs ((scale:ℚ)^2) j:ℝ)) (-15) x hx hx1 hc
  have he := eval_scaled_sum x turanNegCoeffs ((scale:ℚ)^2)
  rw [show turanNegCoeffs.length=37 by decide +kernel] at he
  push_cast at he
  rw [← he] at h
  unfold turanNegCoeffs at h
  rw [eval_iadd,eval_iscale,eval_conv,eval_conv] at h
  calc
    _ = evalList x coeff0*evalList x coeff2/(scale:ℝ)^2 +
      (-1:ℝ)* (evalList x coeff1 * evalList x coeff1)/(scale:ℝ)^2 := by
        norm_num [approximant,coeffList,scale]; ring
    _ ≤ _ := by convert h using 1 <;> push_cast <;> ring

theorem turan_compact_positive {t : ℝ} (ht : 0≤t) (ht1 : t≤441/40000) :
    0<turan analyticS t := by
  let x := t/(441/40000)
  have hx : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := by dsimp [x]; linarith
  let a0 := iteratedDeriv 0 analyticS t
  let b0 := approximant 0 x
  let a1 := iteratedDeriv 1 analyticS t
  let b1 := approximant 1 x
  let a2 := iteratedDeriv 2 analyticS t
  let b2 := approximant 2 x
  have hb0 : |b0| ≤ 45/100 := by simpa [b0,sizes] using approx_abs (⟨0,by decide⟩ : Fin 5) hx hx1
  have hb1 : |b1| ≤ 1674/100 := by simpa [b1,sizes] using approx_abs (⟨1,by decide⟩ : Fin 5) hx hx1
  have hb2 : |b2| ≤ 54145/100 := by simpa [b2,sizes] using approx_abs (⟨2,by decide⟩ : Fin 5) hx hx1
  have he0 : |a0-b0| ≤ 1/1000000 := by simpa [a0,b0,x,eps] using analyticS_approx_error (⟨0,by decide⟩ : Fin 5) CompactProof.actual_coeff_accuracy ht ht1
  have he1 : |a1-b1| ≤ 1/1000000 := by simpa [a1,b1,x,eps] using analyticS_approx_error (⟨1,by decide⟩ : Fin 5) CompactProof.actual_coeff_accuracy ht ht1
  have he2 : |a2-b2| ≤ 1/100000 := by simpa [a2,b2,x,eps] using analyticS_approx_error (⟨2,by decide⟩ : Fin 5) CompactProof.actual_coeff_accuracy ht ht1
  have ha0 : |a0|≤1 := by rw [show a0=(a0-b0)+b0 by ring]; linarith [abs_add_le (a0-b0) b0]
  have ha1 : |a1|≤17 := by rw [show a1=(a1-b1)+b1 by ring]; linarith [abs_add_le (a1-b1) b1]
  have ha2 : |a2|≤542 := by rw [show a2=(a2-b2)+b2 by ring]; linarith [abs_add_le (a2-b2) b2]
  have h02 := abs_le.mp (pair_error a0 a2 b0 b2 1 542 (1/1000000) (1/100000) ha0 ha2 (hb0.trans (by norm_num)) (hb2.trans (by norm_num)) he0 he2)
  have h11 := abs_le.mp (pair_error a1 a1 b1 b1 17 17 (1/1000000) (1/1000000) ha1 ha1 (hb1.trans (by norm_num)) (hb1.trans (by norm_num)) he1 he1)
  have hp := turan_compact_poly_upper x hx hx1
  change b0*b2-b1^2≤-15 at hp
  unfold turan
  rw [← iteratedDeriv_zero (f:=analyticS)]
  change 0<a1^2-a0*a2
  nlinarith only [h02.2,h11.1,hp]

end
end ThetaConcavity
