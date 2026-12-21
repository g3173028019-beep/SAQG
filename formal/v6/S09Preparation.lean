import S09Launch

/-! Construct a fixed-coordinate launch for the normalized physical
velocity. Both the velocity and its spatial derivatives come from one
analytic lift. The spacetime component stays exactly the time axis. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialExtrinsic (skewTraceless)
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialGramProjection
open scoped ContDiff

abbrev Params := ℝ × MI
def spatialRate (V : Params → MI) (q s : MI) (e : ℝ) :=
  fderiv ℝ (fun x => V (e,x)) q s

theorem spatial_identity (V : Params → MI) (q s : MI) (e : ℝ) (h : AnalyticAt ℝ V (e,q)) :
    spatialRate V q s e = fderiv ℝ V (e,q) (0,s) := by
  have R := (h.differentiableAt.hasFDerivAt.comp q
    ((hasFDerivAt_const (𝕜:=ℝ) e q).prodMk (hasFDerivAt_id q))).fderiv
  exact congrArg (fun L : MI →L[ℝ] MI => L s) R

theorem analytic_spatial (V : Params → MI) (q s : MI) (h : AnalyticAt ℝ V (0,q)) :
    AnalyticAt ℝ (spatialRate V q s) 0 := by
  let ev : (Params →L[ℝ] MI) →L[ℝ] MI :=
    ContinuousLinearMap.applyₗ MI (RingHom.id ℝ) ((0,s):Params)
  have a : AnalyticAt ℝ (fun e : ℝ => (e,q)) 0 := analyticAt_id.prod analyticAt_const
  have D := (ev.analyticAt _).comp (h.fderiv.comp (f:=fun e : ℝ => (e,q)) a)
  refine D.congr ?_
  filter_upwards [a.continuousAt.tendsto.eventually h.eventually_analyticAt] with e he
  exact (spatial_identity V q s e he).symm

theorem deriv_spatial (V : Params → MI) (q s : MI) (D : MI → MI)
    (h : AnalyticAt ℝ V (0,q)) (h₁ : ∀ x, HasDerivAt (fun e : ℝ => V (e,x)) (D x) 0) :
    HasDerivAt (spatialRate V q s) (fderiv ℝ D q s) 0 := by
  let W := fderiv ℝ V
  let a := ((1,0):Params)
  let b := ((0,s):Params)
  have U : HasDerivAt (fun e : ℝ => (e,q)) a 0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ q)
  have J := h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 U
  have H := J.clm_apply (hasDerivAt_const (0:ℝ) b)
  have ht : AnalyticAt ℝ (fun x : MI => ((0:ℝ),x)) q := analyticAt_const.prod analyticAt_id
  have D₁ : D =ᶠ[𝓝 q] fun x => W (0,x) a := by
    filter_upwards [ht.continuousAt.tendsto.eventually h.eventually_analyticAt] with x hx
    have G : HasDerivAt (fun e : ℝ => (e,x)) a 0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ x)
    exact (h₁ x).unique (hx.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 G)
  let ev : (Params →L[ℝ] MI) →L[ℝ] MI := ContinuousLinearMap.applyₗ MI (RingHom.id ℝ) a
  have P := (ev.hasFDerivAt.comp q
    (h.fderiv.differentiableAt.hasFDerivAt.comp q
      ((hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) q).prodMk (hasFDerivAt_id q)))).fderiv
  have E : fderiv ℝ D q s = fderiv ℝ W (0,q) b a := by
    rw [D₁.fderiv_eq]
    exact congrArg (fun L : MI →L[ℝ] MI => L s) P
  have hs : ContDiffAt ℝ ω V (0,q) := h.contDiffAt
  have F : fderiv ℝ D q s = fderiv ℝ W (0,q) a b :=
    E.trans (hs.isSymmSndFDerivAt_of_omega.eq b a)
  rw [F]
  simp only [Function.comp_def,map_zero,add_zero] at H
  refine H.congr_of_eventuallyEq ?_
  have G : Tendsto (fun e : ℝ => (e,q)) (𝓝 0) (𝓝 (0,q)) := U.continuousAt.tendsto
  filter_upwards [G.eventually h.eventually_analyticAt] with e he
  exact spatial_identity V q s e he

variable (p : ChartParameters)
def lift (Y : MI → Tangent) (q : MI) := offsetDirection (decodedOffsetLift p q (Y q))
def X₀ (q : MI) := vel p q T
def nativeVelocity (Y : MI → Tangent) (z : Params) :=
  T + (actualMaterialLaunchLapse p.κ z.1 (Y z.2)-1) • lift p (X₀ p) z.2 + z.1 • lift p Y z.2

theorem first_coordinate (Y : MI → Tangent) (z : Params) : (nativeVelocity p Y z).1 = T.1 := by
  simp [nativeVelocity,lift,offsetDirection]

theorem lift_analytic (Y : MI → Tangent) (q : MI) (h : field p q)
    (hD : (offsetDecodedMatrix p q).det ≠ 0) (hY : AnalyticTangent Y q) :
    AnalyticAt ℝ (lift p Y) q :=
  (analyticAt_const : AnalyticAt ℝ (fun _ : MI => (0:Spacetime)) q).prod
    (finite_analytic_mulvec_solve (actual_decoded_matrix_analytic p q h) hD
      (R:=fun x => tangentReadings (Y x)) (analytic_tangent_reading hY))

theorem lift_decodes (Y : MI → Tangent) (q : MI) (h : field p q)
    (hD : (offsetDecodedMatrix p q).det ≠ 0) (hy : skewTraceless (Y q).2) :
    vel p q (lift p Y q) = Y q :=
  decoded_offset_lift_surjective p q _ h.compact hy hD

theorem launch_decodes (Y : MI → Tangent) (q : MI) (h : field p q)
    (hD : (offsetDecodedMatrix p q).det ≠ 0) (hy : skewTraceless (Y q).2) (e : ℝ) :
    vel p q (nativeVelocity p Y (e,q)) = actualMaterialLaunchVelocity p.κ e (X₀ p q) (Y q) := by
  have hX : skewTraceless (X₀ p q).2 := actual_moving_body_tangent p q T h.compact
  unfold nativeVelocity
  dsimp only
  rw [map_add,map_add,map_smul,map_smul,lift_decodes p Y q h hD hy,lift_decodes p _ q h hD hX]
  unfold actualMaterialLaunchVelocity X₀
  rw [sub_smul,one_smul,add_sub_cancel]

theorem launch_analytic (Y : MI → Tangent) (q : MI) (h : field p q)
    (hD : (offsetDecodedMatrix p q).det ≠ 0) (hY : AnalyticTangent Y q) :
    AnalyticAt ℝ (nativeVelocity p Y) (0,q) := by
  have J : AnalyticAt ℝ (fun z : Params => targetPair p.κ (Y z.2) (Y z.2)) (0,q) :=
    AnalyticAt.comp (f:=fun z : Params => z.2) (g:=fun x => targetPair p.κ (Y x) (Y x))
      (targetPair_analytic p.κ hY hY) analyticAt_snd
  have S : AnalyticAt ℝ (fun z : Params => 1 + z.1^2 * targetPair p.κ (Y z.2) (Y z.2)) (0,q) :=
    analyticAt_const.add ((analyticAt_fst.pow 2).mul J)
  have R : AnalyticAt ℝ (fun z : Params => actualMaterialLaunchLapse p.κ z.1 (Y z.2)) (0,q) :=
    (positive_sqrt_analytic _ (by simp)).comp
      (f:=fun z : Params => 1 + z.1^2 * targetPair p.κ (Y z.2) (Y z.2)) S
  have X : AnalyticTangent (X₀ p) q := targetVelocity_analytic h.lab h.compact h.inverse T
  have F : AnalyticAt ℝ (fun z : Params => lift p (X₀ p) z.2) (0,q) :=
    AnalyticAt.comp (f:=fun z : Params => z.2) (g:=lift p (X₀ p)) (lift_analytic p _ q h hD X) analyticAt_snd
  have G : AnalyticAt ℝ (fun z : Params => lift p Y z.2) (0,q) :=
    AnalyticAt.comp (f:=fun z : Params => z.2) (g:=lift p Y) (lift_analytic p _ q h hD hY) analyticAt_snd
  exact (analyticAt_const.add ((R.sub analyticAt_const).smul F)).add (analyticAt_fst.smul G)

theorem launch_deriv (Y : MI → Tangent) (q : MI) :
    HasDerivAt (fun e => nativeVelocity p Y (e,q)) (lift p Y q) 0 := by
  have h : HasDerivAt (fun e : ℝ => 1+e^2*targetPair p.κ (Y q) (Y q)) 0 0 := by
    simpa [id_eq] using
      ((((hasDerivAt_id (0:ℝ)).fun_pow 2).mul_const (targetPair p.κ (Y q) (Y q))).const_add 1)
  have hL : HasDerivAt (fun e => actualMaterialLaunchLapse p.κ e (Y q)) 0 0 := by
    have S := h.sqrt (by norm_num)
    simp only [zero_div] at S
    exact S
  have E := (((hL.sub_const 1).smul_const (lift p (X₀ p) q)).const_add T).fun_add
    ((hasDerivAt_id (0:ℝ)).smul_const (lift p Y q))
  simp only [zero_smul,one_smul,zero_add,id_eq] at E
  exact E

#print axioms launch_decodes
#print axioms launch_analytic
#print axioms deriv_spatial
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
