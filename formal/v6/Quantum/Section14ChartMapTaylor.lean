import Quantum.Section14FiveCoordJetAlgebra
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual C³ chart-map jets. Symmetry of its third Fréchet derivative in
the two different adjacent pairs follows separately: one is the Hessian
symmetry of the derivative field, and the other differentiates the local
Hessian symmetry of the chart map. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Topology ContDiff
open Filter Set
namespace SAQG.Quantum

local notation "E" => Section14ChartCoord
local notation "puncturedZero" => 𝓝[≠] (0:ℝ)

noncomputable def section14D₂ (f : E → E) (p : E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ f) p

noncomputable def section14D₃ (f : E → E) (p : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (section14D₂ f) p

theorem section14Line_hasDerivAt (x : E) (u : ℝ) :
    HasDerivAt (fun t : ℝ => t • x) x u := by
  simpa using (hasDerivAt_id u).smul_const x

theorem section14ChartMap_firstSlope {f : E → E} (hf : ContDiffAt ℝ 3 f 0)
    (hf0 : f 0=0) (x : E) :
    Tendsto (fun t : ℝ => t⁻¹ • f (t • x)) puncturedZero (𝓝 (fderiv ℝ f 0 x)) := by
  have hD := (hf.differentiableAt (by decide)).hasFDerivAt
  have h := hD.comp_hasDerivAt_of_eq 0 (section14Line_hasDerivAt x 0) (by simp)
  simpa [Function.comp_def,hf0] using h.tendsto_slope_zero

theorem section14ChartMap_rate_hasDerivAt {f : E → E} {x y : E} {u : ℝ}
    (hf : ContDiffAt ℝ 2 f (u • x)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (t • x) y) (section14D₂ f (u • x) x y) u := by
  have hD := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have h := (hD.comp_hasDerivAt u (section14Line_hasDerivAt x u)).clm_apply (hasDerivAt_const u y)
  simpa [section14D₂,Function.comp_def] using h

theorem section14ChartMap_rate_firstSlope {f : E → E} (hf : ContDiffAt ℝ 3 f 0) (x y : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (fderiv ℝ f (t • x) y-fderiv ℝ f 0 y))
      puncturedZero (𝓝 (section14D₂ f 0 x y)) := by
  have h2 : ContDiffAt ℝ 2 f ((0:ℝ) • x) := by simpa using hf.of_le (by decide : (2:ℕ∞ω) ≤ 3)
  simpa using (section14ChartMap_rate_hasDerivAt (y := y) h2).tendsto_slope_zero

theorem section14ChartMap_Hessian_symm {f : E → E} {p : E} (hf : ContDiffAt ℝ 3 f p) :
    ∀ x y : E, section14D₂ f p x y=section14D₂ f p y x := by
  exact hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; decide)

theorem section14ChartMap_HessianRate_hasDerivAt {f : E → E} {x y z : E} {u : ℝ}
    (hf : ContDiffAt ℝ 3 f (u • x)) :
    HasDerivAt (fun t : ℝ => section14D₂ f (t • x) y z) (section14D₃ f (u • x) x y z) u := by
  have hD := (((hf.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1)
    (by decide)).differentiableAt (by decide)).hasFDerivAt
  have h := ((hD.comp_hasDerivAt u (section14Line_hasDerivAt x u)).clm_apply
    (hasDerivAt_const u y)).clm_apply (hasDerivAt_const u z)
  unfold section14D₃ section14D₂
  simpa [Function.comp_def] using h

theorem section14ChartMap_third_symm₁ {f : E → E} (hf : ContDiffAt ℝ 3 f 0) :
    ∀ x y z : E, section14D₃ f 0 x y z=section14D₃ f 0 y x z := by
  intro x y z
  have h : IsSymmSndFDerivAt ℝ (fderiv ℝ f) 0 :=
    (hf.fderiv_right (m := 2) (by decide)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  exact congrArg (fun A : E →L[ℝ] E => A z) (h x y)

theorem section14ChartMap_third_symm₂ {f : E → E} {s : Set E} (hs : IsOpen s) (h0 : 0∈s)
    (hf : ContDiffOn ℝ 3 f s) :
    ∀ x y z : E, section14D₃ f 0 x y z=section14D₃ f 0 x z y := by
  intro x y z
  have hf0 : ContDiffAt ℝ 3 f ((0:ℝ) • x) := by
    simpa using (hf 0 h0).contDiffAt (hs.mem_nhds h0)
  have hxy := section14ChartMap_HessianRate_hasDerivAt (y := y) (z := z) hf0
  have hyx := section14ChartMap_HessianRate_hasDerivAt (y := z) (z := y) hf0
  have hLine : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hNear := (hLine.tendsto 0).eventually (show s ∈ 𝓝 ((0:ℝ) • x) by simpa using hs.mem_nhds h0)
  have he : (fun t : ℝ => section14D₂ f (t • x) y z) =ᶠ[𝓝 0]
      (fun t : ℝ => section14D₂ f (t • x) z y) := by
    filter_upwards [hNear] with u hu
    exact section14ChartMap_Hessian_symm ((hf _ hu).contDiffAt (hs.mem_nhds hu)) y z
  simpa using hxy.unique (hyx.congr_of_eventuallyEq he)

private theorem section14SecondTaylor {V : ℝ → E} {W : E}
    (hV : ContDiffAt ℝ 2 V 0) (hFirst : deriv V 0=0) (hSecond : deriv (deriv V) 0=W) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (V t-V 0)) puncturedZero (𝓝 ((1/2:ℝ) • W)) := by
  obtain ⟨s,hs,hSmooth⟩ := hV.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hs
  let I := Metric.ball (0:ℝ) ε
  have hI : IsOpen I := Metric.isOpen_ball
  have h0 : (0:ℝ)∈I := Metric.mem_ball_self hε
  have hUnique := hI.uniqueDiffOn (𝕜 := ℝ)
  have h₁ : iteratedDerivWithin 1 V I 0=0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique (hV.of_le (by decide)) h0,
      iteratedDeriv_one, hFirst]
  have h₂ : iteratedDerivWithin 2 V I 0=W := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique hV h0]
    change iteratedDeriv (1+1) V 0=W
    rw [iteratedDeriv_succ,iteratedDeriv_one,hSecond]
  have hp (t : ℝ) : taylorWithinEval V 2 I 0 t=V 0+((1/2:ℝ)*t^2) • W := by
    change taylorWithinEval V (1+1) I 0 t=_
    rw [taylorWithinEval_succ V 1 I 0 t,h₂,
      taylorWithinEval_succ V 0 I 0 t,h₁,taylor_within_zero_eval]
    norm_num
  have hT : Tendsto (fun t : ℝ => ((t-0)^2)⁻¹ • (V t-taylorWithinEval V 2 I 0 t))
      (𝓝[I] (0:ℝ)) (𝓝 0) := taylor_tendsto (convex_ball (0:ℝ) ε) h0 (hSmooth.mono hBall)
  have hL : Tendsto (fun t : ℝ => (t^2)⁻¹ • (V t-(V 0+((1/2:ℝ)*t^2) • W)))
      puncturedZero (𝓝 0) := by
    simp only [hp,sub_zero] at hT
    rw [hI.nhdsWithin_eq h0] at hT
    exact hT.mono_left nhdsWithin_le_nhds
  have hNe : ∀ᶠ t : ℝ in puncturedZero, t≠0 := by
    filter_upwards [(self_mem_nhdsWithin : ({(0:ℝ)}ᶜ : Set ℝ) ∈ puncturedZero)] with t ht
    exact fun he => ht (by simp [he])
  have hSum := hL.add (tendsto_const_nhds (x := (1/2:ℝ) • W) (f := puncturedZero))
  rw [zero_add] at hSum
  apply hSum.congr'
  filter_upwards [hNe] with t ht
  simp only [sub_add_eq_sub_sub,smul_sub,smul_smul]
  have hC : (t^2)⁻¹*((1/2:ℝ)*t^2)=(1/2:ℝ) := by field_simp [ht]
  rw [hC,sub_add_cancel]

theorem section14ChartMap_rate_secondSlope {f : E → E} {s : Set E} (hs : IsOpen s)
    (h0 : 0∈s) (hf : ContDiffOn ℝ 3 f s) (x y : E) (hSecond : section14D₂ f 0 x y=0) :
    Tendsto (fun t : ℝ => (t^2)⁻¹ • (fderiv ℝ f (t • x) y-fderiv ℝ f 0 y))
      puncturedZero (𝓝 ((1/2:ℝ) • section14D₃ f 0 x x y)) := by
  let V (u : ℝ) := fderiv ℝ f (u • x) y
  let H (u : ℝ) := section14D₂ f (u • x) x y
  have hf0 : ContDiffAt ℝ 3 f ((0:ℝ) • x) := by
    simpa using (hf 0 h0).contDiffAt (hs.mem_nhds h0)
  have hLine : ContDiff ℝ 2 (fun t : ℝ => t • x) := contDiff_id.smul contDiff_const
  have hVS : ContDiffAt ℝ 2 V 0 :=
    ((hf0.fderiv_right (m := 2) (by decide)).comp 0 hLine.contDiffAt).clm_apply contDiffAt_const
  have hNear := (hLine.continuous.tendsto 0).eventually
    (show s ∈ 𝓝 ((0:ℝ) • x) by simpa using hs.mem_nhds h0)
  have hEq : deriv V =ᶠ[𝓝 0] H := by
    filter_upwards [hNear] with u hu
    have h := ((hf _ hu).contDiffAt (hs.mem_nhds hu)).of_le (by decide : (2:ℕ∞ω) ≤ 3)
    exact (section14ChartMap_rate_hasDerivAt h).deriv
  have hF := hEq.eq_of_nhds
  change deriv V 0=section14D₂ f ((0:ℝ) • x) x y at hF
  rw [zero_smul,hSecond] at hF
  have hS := (section14ChartMap_HessianRate_hasDerivAt (y := x) (z := y) hf0).congr_of_eventuallyEq hEq
  have hS' : deriv (deriv V) 0=section14D₃ f 0 x x y := by simpa using hS.deriv
  simpa only [V,zero_smul] using section14SecondTaylor hVS hF hS'

#print axioms section14ChartMap_firstSlope
#print axioms section14ChartMap_rate_firstSlope
#print axioms section14ChartMap_Hessian_symm
#print axioms section14ChartMap_third_symm₁
#print axioms section14ChartMap_third_symm₂
#print axioms section14ChartMap_rate_secondSlope
end SAQG.Quantum
