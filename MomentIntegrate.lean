module
public import MomentSign
public import MomentDecay
@[expose] public section
namespace ThetaConcavity
open Real Set Filter MeasureTheory Matrix
open ThetaLevelNine.Analysis
open scoped ContDiff Topology
noncomputable section

theorem phi_as_Ssq {u : ℝ} (hu : 0≤u) : phi u = S (u^2) := by
  unfold S
  rw [Real.sqrt_sq hu]

theorem Ssq_derivative {u : ℝ} (hu : 0<u) :
    deriv phi u = 2*u*iteratedDeriv 1 S (u^2) := by
  have h := (iterated_hasDerivAt_positive S_contDiffOn_positive (k:=0) (by decide)
    (show 0<u^2 by positivity))
  rw [iteratedDeriv_zero] at h
  have hs : HasDerivAt (fun x : ℝ=>x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
  have hd := h.comp (h:=fun x : ℝ=>x^2) u hs
  have he : phi =ᶠ[𝓝 u] (fun x=>S (x^2)) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact phi_as_Ssq hx.le
  rw [he.deriv_eq]
  have hd' : HasDerivAt (fun x : ℝ=>S (x^2)) (iteratedDeriv 1 S (u^2)*(2*u)) u := hd
  rw [hd'.deriv]
  norm_num
  ring

theorem Ssq_derivative2 {u : ℝ} (hu : 0<u) :
    deriv (deriv phi) u = 2*iteratedDeriv 1 S (u^2)+4*u^2*iteratedDeriv 2 S (u^2) := by
  have h := (iterated_hasDerivAt_positive S_contDiffOn_positive (k:=1) (by decide)
    (show 0<u^2 by positivity))
  have hs : HasDerivAt (fun x : ℝ=>x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
  have hd := h.comp (h:=fun x : ℝ=>x^2) u hs
  have h2 := ((hasDerivAt_id u).const_mul 2).mul hd
  have he : deriv phi =ᶠ[𝓝 u] (fun x=>2*x*iteratedDeriv 1 S (x^2)) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact Ssq_derivative hx
  rw [he.deriv_eq]
  have h2' : HasDerivAt (fun x : ℝ=>2*x*iteratedDeriv 1 S (x^2))
      (2*1*iteratedDeriv 1 S (u^2)+2*u*(iteratedDeriv 2 S (u^2)*(2*u))) u := h2
  rw [h2'.deriv]
  norm_num
  ring

theorem S_deriv1_decay :
    ∃ C : ℝ, 0≤C ∧ ∀ u≥1, |iteratedDeriv 1 S (u^2)| ≤ C*exp (-u) := by
  obtain ⟨C,hC,h⟩ := phi_deriv_decay 1
  refine ⟨C,hC,?_⟩
  intro u hu
  have hu0 : 0<u := by linarith
  have hh := h u hu0.le
  rw [iteratedDeriv_one,Ssq_derivative hu0,abs_mul,abs_of_nonneg (by positivity : 0≤2*u)] at hh
  have hx := abs_nonneg (iteratedDeriv 1 S (u^2))
  nlinarith [mul_nonneg (show 0≤2*u-1 by linarith) hx]

theorem S_deriv2_decay :
    ∃ C : ℝ, 0≤C ∧ ∀ u≥1, |iteratedDeriv 2 S (u^2)| ≤ C*exp (-u) := by
  obtain ⟨C,hC,h⟩ := phi_deriv_decay 2
  obtain ⟨D,hD,h'⟩ := S_deriv1_decay
  refine ⟨C+2*D,by positivity,?_⟩
  intro u hu
  have hu0 : 0<u := by linarith
  have hh := h u hu0.le
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,Ssq_derivative2 hu0] at hh
  have hdiff := abs_sub (2*iteratedDeriv 1 S (u^2)+4*u^2*iteratedDeriv 2 S (u^2))
    (2*iteratedDeriv 1 S (u^2))
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : 0≤4*u^2),
    abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hdiff
  have hx := abs_nonneg (iteratedDeriv 2 S (u^2))
  nlinarith [h' u hu,mul_nonneg (show 0≤4*u^2-1 by nlinarith) hx]

theorem Sfull_deriv_contAt_nonneg (j : ℕ) (hj : j<4) {t : ℝ} (ht : 0≤t) :
    ContinuousAt (iteratedDeriv j Sfull) t := by
  rcases eq_or_lt_of_le ht with rfl|ht
  · have he : iteratedDeriv j Sfull =ᶠ[𝓝 (0:ℝ)] iteratedDeriv j ComplexAnalysis.analyticS := by
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<1/9 by norm_num)] with y hy
      exact (Sfull_eventually_eq_analyticS hy).iteratedDeriv_eq _
    rw [continuousAt_congr he]
    exact (Taylor.derivative_analytic_ball j).hasFPowerSeriesAt.continuousAt
  · have he : iteratedDeriv j Sfull =ᶠ[𝓝 t] iteratedDeriv j S := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact (Sfull_eventually_eq_S hy).iteratedDeriv_eq _
    rw [continuousAt_congr he]
    exact (iterated_hasDerivAt_positive S_contDiffOn_positive hj ht).continuousAt

def sqKernel (j : ℕ) (u : ℝ) := iteratedDeriv j Sfull (u^2)

theorem sqKernel_continuous (j : ℕ) (hj : j<4) : Continuous (sqKernel j) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hs : ContinuousAt (fun y : ℝ=>y^2) u := continuousAt_id.pow 2
  exact (Sfull_deriv_contAt_nonneg j hj (sq_nonneg u)).comp (f:=fun x : ℝ=>x^2) hs

theorem sqKernel_eq {u : ℝ} (hu : 0<u) (j : ℕ) :
    sqKernel j u = iteratedDeriv j S (u^2) :=
  (Sfull_eventually_eq_S (show 0<u^2 by positivity)).iteratedDeriv_eq j

theorem sqKernel0_eq {u : ℝ} (hu : 0<u) : sqKernel 0 u=phi u := by
  rw [sqKernel_eq hu,iteratedDeriv_zero,←phi_as_Ssq hu.le]

theorem sqKernel_decay (j : ℕ) (hj : j≤2) :
    ∃ C : ℝ, 0≤C ∧ ∀ u≥1, |sqKernel j u| ≤ C*exp (-u) := by
  interval_cases j
  · obtain ⟨C,hC,h⟩ := phi_deriv_decay 0
    refine ⟨C,hC,?_⟩
    intro u hu
    rw [sqKernel0_eq (by linarith)]
    simpa [iteratedDeriv_zero] using h u (by linarith)
  · obtain ⟨C,hC,h⟩ := S_deriv1_decay
    exact ⟨C,hC,fun u hu=>by rw [sqKernel_eq (by linarith)]; exact h u hu⟩
  · obtain ⟨C,hC,h⟩ := S_deriv2_decay
    exact ⟨C,hC,fun u hu=>by rw [sqKernel_eq (by linarith)]; exact h u hu⟩

theorem pow_sqKernel_integrable (m j : ℕ) (hj : j≤2) :
    IntegrableOn (fun u : ℝ=>u^m*sqKernel j u) (Ioi 0) := by
  have hcon : Continuous (fun u : ℝ=>u^m*sqKernel j u) :=
    (continuous_id.pow m).mul (sqKernel_continuous j (by omega))
  have hlocal : IntegrableOn (fun u : ℝ=>u^m*sqKernel j u) (Ioc 0 1) :=
    (hcon.integrableOn_Icc : IntegrableOn _ (Icc (0:ℝ) 1)).mono_set Ioc_subset_Icc_self
  obtain ⟨C,hC,h⟩ := sqKernel_decay j hj
  have hmajor : IntegrableOn (fun u : ℝ=>u^m*exp (-u)) (Ioi 0) := by
    have hh := integrableOn_rpow_mul_exp_neg_rpow (s:=(m:ℝ)) (p:=1)
      (by linarith [Nat.cast_nonneg (α:=ℝ) m] : -1<(m:ℝ)) zero_lt_one
    simpa [Real.rpow_natCast] using hh
  have htail : IntegrableOn (fun u : ℝ=>u^m*sqKernel j u) (Ioi 1) := by
    apply ((hmajor.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))).const_mul C).mono'
      hcon.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 1<u at hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤u) _)]
    calc
      _ ≤ u^m*(C*exp (-u)) := mul_le_mul_of_nonneg_left (h u hu.le) (pow_nonneg (by linarith : 0≤u) _)
      _ = _ := by ring
  rw [show Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 by ext x; simp]
  exact hlocal.union htail

theorem pow_sqKernel_tendsto_atTop (m j : ℕ) (hj : j≤2) :
    Tendsto (fun u : ℝ=>u^m*sqKernel j u) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := sqKernel_decay j hj
  apply squeeze_zero_norm' (a:=fun u : ℝ=>C*(u^m*exp (-u)))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤u) _)]
    calc
      _ ≤ u^m*(C*exp (-u)) := mul_le_mul_of_nonneg_left (h u hu) (by positivity)
      _ = _ := by ring
  · simpa using (tendsto_const_nhds (x:=C)).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m)

theorem pow_sqKernel_tendsto_zero (m j : ℕ) (hm : 0<m) (hj : j≤2) :
    Tendsto (fun u : ℝ=>u^m*sqKernel j u) (𝓝[>] 0) (𝓝 0) := by
  have hh : Continuous (fun u : ℝ=>u^m*sqKernel j u) :=
    (continuous_id.pow m).mul (sqKernel_continuous j (by omega))
  have h0 := hh.continuousAt (x:=0)
  change Tendsto (fun u : ℝ=>u^m*sqKernel j u) (𝓝 0) (𝓝 (0^m*sqKernel j 0)) at h0
  rw [zero_pow (Nat.ne_of_gt hm),zero_mul] at h0
  exact h0.mono_left nhdsWithin_le_nhds

theorem sqKernel_derivative (j : ℕ) (hj : j<3) {u : ℝ} (hu : 0<u) :
    HasDerivAt (sqKernel j) (2*u*sqKernel (j+1) u) u := by
  have h := iterated_hasDerivAt_positive S_contDiffOn_positive (k:=j) (by omega)
    (show 0<u^2 by positivity)
  have hs : HasDerivAt (fun x : ℝ=>x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
  have hc := h.comp (h:=fun x : ℝ=>x^2) u hs
  have he : (fun y : ℝ=>iteratedDeriv j S (y^2)) =ᶠ[𝓝 u] sqKernel j := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact (sqKernel_eq hx j).symm
  rw [sqKernel_eq hu]
  convert hc.congr_of_eventuallyEq he.symm using 1
  norm_num
  ring

def momentInt (m j : ℕ) : ℝ := ∫ u in Ioi 0, u^m*sqKernel j u

theorem momentInt_recurrence (r j : ℕ) (hj : j≤1) :
    2*momentInt (r+2) (j+1) = -((r+1:ℕ):ℝ)*momentInt r j := by
  have hU : ∀ u∈Ioi (0:ℝ), HasDerivAt (fun x : ℝ=>x^(r+1))
      (((r+1:ℕ):ℝ)*u^r) u := by
    intro u hu
    simpa using hasDerivAt_pow (r+1) u
  have hV : ∀ u∈Ioi (0:ℝ), HasDerivAt (sqKernel j) (2*u*sqKernel (j+1) u) u :=
    fun u hu => sqKernel_derivative j (by omega) hu
  have hI1 : IntegrableOn (fun u : ℝ=>u^(r+1)*(2*u*sqKernel (j+1) u)) (Ioi 0) := by
    rw [show (fun u : ℝ=>u^(r+1)*(2*u*sqKernel (j+1) u)) =
      fun u=>2*(u^(r+2)*sqKernel (j+1) u) by funext u; rw [pow_succ]; ring]
    exact (pow_sqKernel_integrable (r+2) (j+1) (by omega)).const_mul 2
  have hI2 : IntegrableOn (fun u : ℝ=>((r+1:ℕ):ℝ)*u^r*sqKernel j u) (Ioi 0) := by
    rw [show (fun u : ℝ=>((r+1:ℕ):ℝ)*u^r*sqKernel j u) =
      fun u=>((r+1:ℕ):ℝ)*(u^r*sqKernel j u) by funext u; ring]
    exact (pow_sqKernel_integrable r j (by omega)).const_mul _
  have hb := integral_Ioi_mul_deriv_eq_deriv_mul hU hV hI1 hI2
    (pow_sqKernel_tendsto_zero (r+1) j (by omega) (by omega))
    (pow_sqKernel_tendsto_atTop (r+1) j (by omega))
  rw [show (fun u : ℝ=>u^(r+1)*(2*u*sqKernel (j+1) u)) =
      fun u=>2*(u^(r+2)*sqKernel (j+1) u) by funext u; rw [pow_succ]; ring,
    show (fun u : ℝ=>((r+1:ℕ):ℝ)*u^r*sqKernel j u) =
      fun u=>((r+1:ℕ):ℝ)*(u^r*sqKernel j u) by funext u; ring,
    integral_const_mul,integral_const_mul] at hb
  simp only [sub_zero,zero_sub] at hb
  unfold momentInt
  linarith

def bActual (n : ℕ) : ℝ := ∫ u in Ioi 0, u^(2*n)*phi u

theorem bActual_eq (n : ℕ) : bActual n = momentInt (2*n) 0 := by
  unfold bActual momentInt
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [sqKernel0_eq hu]

theorem bActual_nonneg (n : ℕ) : 0≤bActual n := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (pow_nonneg hu.le _) (phi_pos_nonneg hu.le).le

theorem bActual_ibp1 (n : ℕ) :
    -2*momentInt (2*n+2) 1 = (2*(n:ℝ)+1)*bActual n := by
  have h := momentInt_recurrence (2*n) 0 (by decide)
  push_cast at h
  rw [bActual_eq]
  linarith

theorem bActual_ibp2 (n : ℕ) :
    4*momentInt (2*n+4) 2 = (2*(n:ℝ)+3)*(2*(n:ℝ)+1)*bActual n := by
  have h := momentInt_recurrence (2*n+2) 1 (by decide)
  push_cast at h
  have h1 := bActual_ibp1 n
  nlinarith

theorem actual_moment_integrable (n : ℕ) (i j : Fin 3) :
    IntegrableOn (fun u : ℝ=>momentF n i u*momentG j u) (Ioi 0) := by
  let m := 2*n+4+2*i.val
  fin_cases j
  · apply (IntegrableOn.congr_fun (f:=fun x : ℝ=>4*(x^m*sqKernel 2 x)) ((pow_sqKernel_integrable m 2 (by decide)).const_mul 4) _ measurableSet_Ioi)
    intro u hu
    simp [momentF,momentG,m,sqKernel_eq hu]
    ring
  · apply (IntegrableOn.congr_fun (f:=fun x : ℝ=>-2*(x^m*sqKernel 1 x)) ((pow_sqKernel_integrable m 1 (by decide)).const_mul (-2)) _ measurableSet_Ioi)
    intro u hu
    simp [momentF,momentG,m,sqKernel_eq hu]
    ring
  · apply (pow_sqKernel_integrable m 0 (by decide)).congr_fun _ measurableSet_Ioi
    intro u hu
    simp [momentF,momentG,m,sqKernel_eq hu,iteratedDeriv_zero]

theorem actual_first_col (n : ℕ) :
    (∫ u in Ioi (0:ℝ), u^(2*n+4)*(4*iteratedDeriv 2 S (u^2))) =
      (2*(n:ℝ)+3)*(2*(n:ℝ)+1)*bActual n := by
  rw [←bActual_ibp2]
  unfold momentInt
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [sqKernel_eq hu]
  ring

theorem actual_second_col (n : ℕ) :
    (∫ u in Ioi (0:ℝ), u^(2*n+4)*(-2*iteratedDeriv 1 S (u^2))) =
      (2*(n:ℝ)+3)*bActual (n+1) := by
  have h := bActual_ibp1 (n+1)
  push_cast at h
  rw [show 2*(n+1)+2=2*n+4 by omega] at h
  rw [show 2*(n:ℝ)+3=2*((n:ℝ)+1)+1 by ring,←h]
  unfold momentInt
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [sqKernel_eq hu]
  ring

theorem actual_third_col (n : ℕ) :
    (∫ u in Ioi (0:ℝ), u^(2*n+4)*S (u^2)) = bActual (n+2) := by
  unfold bActual
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [←phi_as_Ssq hu.le,show 2*(n+2)=2*n+4 by omega]

theorem moment_actual_matrix_eq (n : ℕ) :
    moments3 (volume.restrict (Ioi (0:ℝ))) (momentF n) momentG = momentIBPMatrix bActual n := by
  ext i j
  have h : 2*n+4+2*i.val=2*(n+i.val)+4 := by omega
  fin_cases j
  · change (∫ u in Ioi (0:ℝ), u^(2*n+4+2*i.val)*(4*iteratedDeriv 2 S (u^2))) = _
    rw [h,actual_first_col]
    fin_cases i <;> simp [momentIBPMatrix] <;> ring_nf <;> simp
  · change (∫ u in Ioi (0:ℝ), u^(2*n+4+2*i.val)*(-2*iteratedDeriv 1 S (u^2))) = _
    rw [h,actual_second_col]
    fin_cases i <;> simp [momentIBPMatrix] <;> ring_nf <;> simp
  · change (∫ u in Ioi (0:ℝ), u^(2*n+4+2*i.val)*S (u^2)) = _
    rw [h,actual_third_col]
    fin_cases i <;> simp [momentIBPMatrix] <;> ring_nf <;> simp
theorem actual_Hankel_nonpos (n : ℕ) : (momentHankel bActual n).det ≤ 0 := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have hint := andreief3 μ (momentF n) momentG (actual_moment_integrable n)
  have hAE : ∀ᵐ u ∂μ.prod (μ.prod μ), 0<u.1 ∧ 0<u.2.1 ∧ 0<u.2.2 := by
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with a ha
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with b hb
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with c hc
    exact ⟨ha,hb,hc⟩
  have hneg := integral_nonpos_of_ae (μ:=μ.prod (μ.prod μ))
    (f:=fun z=> (Matrix.of fun i j : Fin 3 => momentF n i (coord3 z j)).det *
      (Matrix.of fun i j : Fin 3 => momentG i (coord3 z j)).det)
    (hAE.mono fun z hz => momentProduct_nonpos n hz.1 hz.2.1 hz.2.2)
  rw [hint,moment_actual_matrix_eq] at hneg
  rw [moment_det_normalization]
  have hw := momentWeight_pos (n+2)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

def actualGamma (n : ℕ) := momentGamma bActual n
def actualTuran (n : ℕ) := (actualGamma n)^2-actualGamma (n-1)*actualGamma (n+1)

/-- Published Corollary 1.3 for the actual normalized theta moment sequence. -/
theorem actual_double_turan (k : ℕ) (hk : 2≤k) :
    0≤(actualTuran k)^2-actualTuran (k-1)*actualTuran (k+1) := by
  let n := k-2
  have hk' : k=n+2 := by dsimp [n]; omega
  rw [hk']
  have hh := actual_Hankel_nonpos n
  have hpos : 0≤actualGamma (n+2) := mul_nonneg (momentWeight_pos _).le (bActual_nonneg _)
  have h := double_turan_of_hankel_nonpos hpos hh
  unfold actualTuran
  rw [show n+2-1=n+1 by omega,show n+2+1=n+3 by omega,show n+1-1=n by omega,show n+1+1=n+2 by omega,show n+3-1=n+2 by omega,show n+3+1=n+4 by omega]
  exact h

end
end ThetaConcavity
