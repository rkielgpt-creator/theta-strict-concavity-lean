module

public import TransitionCertificate

@[expose] public section
namespace ThetaConcavity.Transition
open Real Finset
open ThetaConcavity.Interval ThetaConcavity.Enclosure ThetaLevelNine.Analysis
noncomputable section

theorem transition_q_bounds {r : ℝ} (hr : 0≤r) (hr1 : r≤1/4) :
    3 ≤ q 1 r ∧ q 1 r ≤ 855/100 := by
  simp only [q,Nat.cast_one,one_pow,mul_one]
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0≤4*r)) Real.pi_pos.le
    linarith [Real.pi_gt_three]
  · calc
      _ ≤ Real.pi*exp 1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) Real.pi_pos.le
      _ ≤ (22/7:ℝ)*(2.719:ℝ) := mul_le_mul (by linarith [Real.pi_lt_d20]) (by linarith [Real.exp_one_lt_d9]) (by positivity) (by norm_num)
      _ ≤ _ := by norm_num

theorem epsilon_interval {r Qa qb elo ehi : ℝ} (hqa : Qa≤q 1 r) (hqb : q 1 r≤qb)
    (hlo : 0<elo) (hhi : 0<ehi)
    (hl : exp (3*qb)≤4/elo) (hu : 4/ehi≤exp (3*Qa)) :
    Mem (epsilon r) ⟨elo,ehi⟩ := by
  unfold epsilon Mem
  rw [show -3*q 1 r = -(3*q 1 r) by ring,exp_neg,← div_eq_mul_inv]
  constructor
  · apply (le_div_iff₀ (exp_pos _)).mpr
    calc
      _ ≤ elo*exp (3*qb) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hlo.le
      _ ≤ _ := by
        have h := (le_div_iff₀ hlo).mp hl
        linarith
  · apply (div_le_iff₀ (exp_pos _)).mpr
    calc
      _ ≤ ehi*exp (3*Qa) := by
        have h := (div_le_iff₀ hhi).mp hu
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hhi.le

theorem omitted_exp_bound {r Qa E : ℝ} (hqa : Qa≤q 1 r) (hE : 0<E)
    (he : 1/E≤exp (8*Qa)) : exp (-8*q 1 r)≤E := by
  rw [show -8*q 1 r=-(8*q 1 r) by ring,exp_neg]
  exact (inv_le_comm₀ (exp_pos _) hE).2 (by
    rw [← one_div]
    exact he.trans (exp_le_exp.mpr (by linarith)))

theorem expanded_det_upper {r q e h t1l t1u t2l t2u t3l t3u el eu : ℝ}
    (he : Mem e ⟨el,eu⟩) (hh : H r q≤h)
    (h1 : Mem (T1 r q) ⟨t1l,t1u⟩) (h2 : Mem (T2 r q) ⟨t2l,t2u⟩)
    (h3 : Mem (T3 r q) ⟨t3l,t3u⟩) :
    two_mode r q e ≤ h+
      (Interval.mul ⟨el,eu⟩ ⟨t1l,t1u⟩).hi+
      (Interval.mul (Interval.mul ⟨el,eu⟩ ⟨el,eu⟩) ⟨t2l,t2u⟩).hi+
      (Interval.mul (Interval.mul (Interval.mul ⟨el,eu⟩ ⟨el,eu⟩) ⟨el,eu⟩) ⟨t3l,t3u⟩).hi := by
  have hm1 := (Interval.mul_sound he h1).2
  have hm2 := (Interval.mul_sound (Interval.mul_sound he he) h2).2
  have hm3 := (Interval.mul_sound (Interval.mul_sound (Interval.mul_sound he he) he) h3).2
  rw [two_mode_interference]
  rw [pow_two]
  have heq : e^3=e*e*e := by ring
  rw [heq]
  linarith

-- Tetrachromatic determinant comparison using uniform positive factor bounds.
def twoTerm (j : ℕ) (r : ℝ) : ℝ := p j r (q 1 r)+epsilon r*p j r (4*q 1 r)

theorem trans_mode_abs {j : ℕ} {r u v : ℝ}
    (h : |twoTerm j r|≤u) (hρ : |rho j r|≤v) : |A j r|≤u+v := by
  rw [two_mode_decomposition]
  change |twoTerm j r+rho j r|≤_
  exact (abs_add_le ..).trans (add_le_add h hρ)

theorem trans_mode_error (j : ℕ) (r : ℝ) : A j r-twoTerm j r=rho j r := by
  rw [two_mode_decomposition]
  unfold twoTerm
  ring

end
end ThetaConcavity.Transition
