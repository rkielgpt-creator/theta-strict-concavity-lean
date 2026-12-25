module
public import GlobalProof
@[expose] public section
namespace ThetaConcavity
open Real Finset Matrix ThetaConcavity.Coefficients ThetaConcavity.ComplexAnalysis
open ThetaConcavity.CompactProof ThetaConcavity.Interval ThetaConcavity.Taylor
open scoped Topology
noncomputable section

def qiDet : (n : ℕ) → Matrix (Fin n) (Fin n) QI → QI
  | 0, _ => QI.pt 1
  | n+1, A =>
    let term := fun j : Fin (n+1) =>
      QI.mul (QI.mul (QI.pt ((-1:ℚ)^j.val)) (A 0 j)) (qiDet n (A.submatrix Fin.succ j.succAbove))
    ⟨∑ j : Fin (n+1), (term j).lo, ∑ j : Fin (n+1), (term j).hi⟩

theorem qiDet_sound (n : ℕ) (A : Matrix (Fin n) (Fin n) QI)
    (M : Matrix (Fin n) (Fin n) ℝ) (h : ∀ i j, Mem (M i j) (A i j).toReal) :
    Mem M.det (qiDet n A).toReal := by
  induction n with
  | zero => simp [qiDet,Mem,QI.toReal,QI.pt]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero,qiDet]
    let b := fun j : Fin (n+1) =>
      QI.mul (QI.mul (QI.pt ((-1:ℚ)^j.val)) (A 0 j))
        (qiDet n (A.submatrix Fin.succ j.succAbove))
    have hb (j : Fin (n+1)) :
        Mem ((-1:ℝ)^j.val*M 0 j*(M.submatrix Fin.succ j.succAbove).det) (b j).toReal := by
      have hsgn : Mem ((-1:ℝ)^j.val) (QI.pt ((-1:ℚ)^j.val)).toReal := by
        simpa [Rat.cast_pow] using QI.pt_sound ((-1:ℚ)^j.val)
      exact QI.mul_sound (QI.mul_sound hsgn (h 0 j)) (ih _ _ (fun i k => h _ _))
    unfold Mem QI.toReal
    push_cast
    exact ⟨Finset.sum_le_sum (fun j _=> (hb j).1),Finset.sum_le_sum (fun j _=> (hb j).2)⟩

def rankFiveI : Matrix (Fin 5) (Fin 5) QI :=
  fun i j => QI.mul (QI.pt ((i.val+j.val).factorial:ℚ)) (rounded (i.val+j.val))

def D5 (g : ℝ→ℝ) (t : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 5 => iteratedDeriv (i.val+j.val) g t).det

theorem analyticS_derivative_at_zero (j : ℕ) :
    iteratedDeriv j analyticS 0 = (j.factorial:ℝ)*evenCoeff j := by
  have h := analyticS_analytic_ball.factorial_smul (1:ℝ) j
  rw [evenP,FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,mul_one,nsmul_eq_mul] at h
  exact h.symm

theorem rankFive_mem : Mem (D5 analyticS 0) (qiDet 5 rankFiveI).toReal := by
  unfold D5
  apply qiDet_sound
  intro i j
  simp only [Matrix.of_apply,rankFiveI,analyticS_derivative_at_zero]
  have h := QI.mul_sound (QI.pt_sound ((i.val+j.val).factorial:ℚ)) (actual_rounded (n:=i.val+j.val) (by omega))
  push_cast at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rankFive_interval_check :
    (-332228:ℚ)*10^18 ≤ (qiDet 5 rankFiveI).lo ∧
    (qiDet 5 rankFiveI).hi ≤ (-332227:ℚ)*10^18 := by
  decide +kernel

theorem rankFive_at_zero :
    -(332228:ℝ)*10^18 ≤ D5 Sfull 0 ∧ D5 Sfull 0 ≤ -(332227:ℝ)*10^18 := by
  have h := Sfull_eventually_eq_analyticS (t:=0) (by norm_num)
  have hD : D5 Sfull 0=D5 analyticS 0 := by
    unfold D5
    congr 1
    ext i j
    exact h.iteratedDeriv_eq _
  rw [hD]
  obtain ⟨hl,hh⟩ := rankFive_interval_check
  have hlr : (-332228:ℝ)*10^18 ≤ (qiDet 5 rankFiveI).lo := by exact_mod_cast hl
  have hhr : ((qiDet 5 rankFiveI).hi:ℝ) ≤ (-332227:ℝ)*10^18 := by exact_mod_cast hh
  exact ⟨hlr.trans rankFive_mem.1,rankFive_mem.2.trans hhr⟩

theorem rankFive_negative : D5 Sfull 0 < -(3:ℝ)*10^23 := by
  linarith [rankFive_at_zero.2]

theorem D5_eventually_eq {g h : ℝ→ℝ} {t : ℝ} (he : g =ᶠ[𝓝 t] h) :
    D5 g t = D5 h t := by
  unfold D5
  congr 1
  ext i j
  exact he.iteratedDeriv_eq _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem rankFive_local_negative : ∃ η : ℝ, 0<η ∧
    ∀ t : ℝ, 0≤t → t<η → D5 Sfull t < 0 := by
  have hmat : ContinuousAt (fun t : ℝ => Matrix.of fun i j : Fin 5 => iteratedDeriv (i.val+j.val) analyticS t) 0 := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact (derivative_analytic_ball (i.val+j.val)).hasFPowerSeriesAt.continuousAt
  have hdet : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ => A.det) :=
    continuous_id.matrix_det
  have hD : ContinuousAt (D5 analyticS) 0 := by
    unfold D5
    exact hdet.continuousAt.comp hmat
  have hz : D5 analyticS 0<0 := by
    rw [←D5_eventually_eq (Sfull_eventually_eq_analyticS (t:=0) (by norm_num))]
    exact rankFive_negative.trans (by norm_num)
  have hN : {t : ℝ | D5 analyticS t<0} ∈ 𝓝 (0:ℝ) :=
    hD.eventually (Iio_mem_nhds hz)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨min ε (1/9),lt_min hε (by norm_num),?_⟩
  intro t ht htη
  have ht9 := lt_of_lt_of_le htη (min_le_right ε (1/9))
  rw [D5_eventually_eq (Sfull_eventually_eq_analyticS ht9)]
  have htb : t∈Metric.ball (0:ℝ) ε := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg ht] using lt_of_lt_of_le htη (min_le_left ε (1/9))
  exact hball htb

end
end ThetaConcavity
