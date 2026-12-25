module
public import RayApplication
@[expose] public section
namespace ThetaConcavity
open Real Filter Topology Set ThetaLevelNine.Analysis Polynomial
open scoped ContDiff
noncomputable section

def turan (g : ℝ→ℝ) (x : ℝ) := (iteratedDeriv 1 g x)^2-g x*iteratedDeriv 2 g x

theorem S_contDiffOn_positive : ContDiffOn ℝ 4 S (Ioi 0) := by
  intro x hx
  exact (phi_contDiff.of_le (by norm_num : (4:ℕ∞ω)≤∞)).contDiffAt.comp_contDiffWithinAt x
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt

theorem iterated_hasDerivAt_positive {g : ℝ→ℝ} (hg : ContDiffOn ℝ 4 g (Ioi 0)) {k : ℕ}
    (hk : k < 4) {x : ℝ} (hx : 0<x) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g x) x := by
  have hd := hg.differentiableOn_iteratedDerivWithin (m:=k) (by exact_mod_cast hk) isOpen_Ioi.uniqueDiffOn
  have hdeq := hd.congr (fun y hy => (iteratedDerivWithin_of_isOpen (f:=g) (n:=k) isOpen_Ioi hy).symm)
  rw [iteratedDeriv_succ]
  exact ((hdeq.differentiableAt (Ioi_mem_nhds hx))).hasDerivAt

theorem turan_deriv {g : ℝ→ℝ} (hg : ContDiffOn ℝ 4 g (Ioi 0)) {x : ℝ} (hx : 0<x) :
    HasDerivAt (turan g) (iteratedDeriv 1 g x*iteratedDeriv 2 g x-g x*iteratedDeriv 3 g x) x := by
  have h0 := iterated_hasDerivAt_positive hg (k:=0) (by decide) hx
  rw [iteratedDeriv_zero] at h0
  have h1 := iterated_hasDerivAt_positive hg (k:=1) (by decide) hx
  have h2 := iterated_hasDerivAt_positive hg (k:=2) (by decide) hx
  convert (h1.pow 2).sub (h0.mul h2) using 1
  · rfl
  · norm_num
    ring

theorem turan_deriv2 {g : ℝ→ℝ} (hg : ContDiffOn ℝ 4 g (Ioi 0)) {x : ℝ} (hx : 0<x) :
    HasDerivAt (deriv (turan g)) ((iteratedDeriv 2 g x)^2-g x*iteratedDeriv 4 g x) x := by
  have h0 := iterated_hasDerivAt_positive hg (k:=0) (by decide) hx
  rw [iteratedDeriv_zero] at h0
  have h1 := iterated_hasDerivAt_positive hg (k:=1) (by decide) hx
  have h2 := iterated_hasDerivAt_positive hg (k:=2) (by decide) hx
  have h3 := iterated_hasDerivAt_positive hg (k:=3) (by decide) hx
  have h := (h1.mul h2).sub (h0.mul h3)
  have he : deriv (turan g) =ᶠ[𝓝 x] fun y => iteratedDeriv 1 g y*iteratedDeriv 2 g y-g y*iteratedDeriv 3 g y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (turan_deriv hg hy).deriv
  convert h.congr_of_eventuallyEq he using 1
  norm_num
  ring

theorem log_turan_second {g : ℝ→ℝ} (hg : ContDiffOn ℝ 4 g (Ioi 0)) {x : ℝ}
    (hx : 0<x) (hF : 0<turan g x) :
    iteratedDeriv 2 (fun y => log (turan g y)) x = g x*D3 g x/(turan g x)^2 := by
  have h1 := turan_deriv hg hx
  have h2 := turan_deriv2 hg hx
  have hc : ContinuousAt (turan g) x := h1.continuousAt
  have hp : ∀ᶠ y in 𝓝 x, 0<turan g y := hc.eventually (Ioi_mem_nhds hF)
  have hh : deriv (fun y => log (turan g y)) =ᶠ[𝓝 x] fun y => deriv (turan g) y/turan g y := by
    filter_upwards [Ioi_mem_nhds hx,hp] with y hy hFy
    rw [(turan_deriv hg hy).log (ne_of_gt hFy) |>.deriv]
    rw [(turan_deriv hg hy).deriv]
  have hq := h2.div h1 (ne_of_gt hF)
  rw [iteratedDeriv_succ,iteratedDeriv_one,hh.deriv_eq]
  change deriv (deriv (turan g) / turan g) x = _
  rw [hq.deriv]
  rw [h1.deriv]
  have hi := turan_hankel_identity (g x) (iteratedDeriv 1 g x) (iteratedDeriv 2 g x) (iteratedDeriv 3 g x) (iteratedDeriv 4 g x)
  unfold turan D3 at *
  congr 1
  linarith [hi]
theorem phi_pos_nonneg {r : ℝ} (hr : 0≤r) : 0<phi r := by
  rw [phi_eq_series]
  unfold series
  have hq (n : ℕ) : 3<q (n+1) r := by
    unfold q
    have hm : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have he : 1≤exp (4*r) := Real.one_le_exp (by positivity)
    calc
      3 < π := Real.pi_gt_three
      _ ≤ π*((n+1:ℕ):ℝ)^2*exp (4*r) := by nlinarith [mul_nonneg (show 0≤π by positivity) (show 0≤((n+1:ℕ):ℝ)^2-1 by nlinarith),mul_nonneg (show 0≤π*((n+1:ℕ):ℝ)^2 by positivity) (show 0≤exp (4*r)-1 by linarith)]
  have hp (n : ℕ) : 0<mode 1 (X*(C 2*X-C 3)) (n+1) r := by
    unfold mode
    simp only [eval_mul,eval_sub,eval_C,eval_X]
    have hqn := hq n
    have hqn0 : 0<q (n+1) r := by linarith
    have hterm : 0<2*q (n+1) r-3 := by linarith
    positivity
  exact (mode_summable 1 (X*(C 2*X-C 3)) r).tsum_pos (fun n => (hp n).le) 0 (hp 0)

theorem S_pos (t : ℝ) : 0<S t := phi_pos_nonneg (Real.sqrt_nonneg t)

end
end ThetaConcavity
