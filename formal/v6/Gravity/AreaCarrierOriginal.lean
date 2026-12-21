import Gravity.AreaCarrierSheetEuler
import Gravity.AreaCarrierProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Joins actual determinant-plus-two-form variation to the true ordinary
horizontal dynamics, including the close of the time-component gauge
and homogeneous evolution of its internal kinematic consistency error. -/
open scoped SAQG.Foundation.WessZumino
open SAQG.Foundation SAQG.Foundation.WessZumino
noncomputable section
namespace SAQG.Gravity.AreaCarrier
set_option maxHeartbeats 1700000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem original_carrier_alpha_is_log_rate (lam : SheetChart→ℝ)
    (p : SheetChart) (hd : DifferentiableAt ℝ lam p) (hp : 0<lam p) :
    carrierAlpha lam p= -dR (fun q => Real.log (lam q)) p nullU := by
  have h := (Real.hasDerivAt_log hp.ne').hasFDerivAt.comp p hd.hasFDerivAt
  unfold carrierAlpha dR
  change -(fderiv ℝ lam p nullU)/(lam p)= -(fderiv ℝ (Real.log ∘ lam) p nullU)
  rw [h.fderiv]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

/-- The original map E–L equation on one physical product sheet has
no ordinary torsion component. The contemporaneous vertical effect
is not reabsorbed into a free ordinary force. -/
theorem original_actual_carrier_horizontal_force
    (G : NullTargetMetric (X×Y)) (g : NullTargetMetric X) (h : NullTargetMetric Y)
    (hG : IsCarrierProductMetric G g h) (B : WZTwoFormOn Y)
    (hB : ContDiff ℝ 1 B)
    (T : ℝ) (hT : T≠0) (Z : SheetChart→X×Y) (hZ : ContDiff ℝ 2 Z)
    (lam Λ : SheetChart→ℝ) (hl : ContDiff ℝ 1 lam) (hpos : ∀ q,0<lam q)
    (p : SheetChart) (hΛ : 0<Λ p) (hg : carrierGaugeAt G Z lam Λ p)
    (crit : actualCarrierInteriorCritical G (compactCarrierPullback (X:=X) B) T Z lam hl hpos p)
    (Hsharp : X×Y) (raised : ∀ w,G.metric (Z p) w Hsharp=
      extDeriv (compactCarrierPullback (X:=X) B) (Z p)
        ![w,carrierTimeVelocity Z p,carrierEdgeVelocity Z lam p]) :
    let Zx := fun q => (Z q).1
    let V := fun q => (carrierTimeVelocity Z q).1
    let E := fun q => (carrierEdgeVelocity Z lam q).1
    carrierAlongTime g Zx V p-carrierAlongEdge g Zx E lam p=carrierAlpha lam p • V p := by
  intro Zx V E
  let VV := carrierTimeVelocity Z
  let EE := carrierEdgeVelocity Z lam
  have hF := original_carrier_determinant_force G (compactCarrierPullback (X:=X) B)
    (actual_carrier_compact_pullback_smooth B hB) T hT Z hZ lam Λ hl hpos p hΛ hg crit Hsharp raised
  have hZero := actual_carrier_raised_torsion_horizontal_zero G g h hG B hB (Z p) (VV p) (EE p) Hsharp raised
  have hZp := hZ.differentiable (by decide) p
  have hVp : DifferentiableAt ℝ VV p := (nullEmbedJet_contDiff Z hZ nullU).differentiable (by decide) p
  have hEp : DifferentiableAt ℝ EE p := ((hl.inv (fun q => (hpos q).ne')).smul
    (nullEmbedJet_contDiff Z hZ nullV)).differentiable (by decide) p
  have hlift := congrArg (@Prod.fst X Y) hF
  change (nullEmbedCov G Z VV p nullU).1-(lam p)⁻¹ • (nullEmbedCov G Z EE p nullV).1=
    carrierAlpha lam p • V p+Hsharp.1 at hlift
  rw [actual_carrier_covariant_horizontal_projection G g h hG Z VV p nullU hZp hVp,
      actual_carrier_covariant_horizontal_projection G g h hG Z EE p nullV hZp hEp,hZero,add_zero] at hlift
  exact hlift

/-- With time-one mean u and time-zero separator z, the time Christoffel
contraction fixes the gauge rate from the projected physical equation. -/
theorem original_actual_carrier_time_connection_rate (g : NullTargetMetric X)
    (Z V E : SheetChart→X) (lam : SheetChart→ℝ) (p : SheetChart)
    (time : X→L[ℝ] ℝ)
    (hV : DifferentiableAt ℝ V p) (hE : DifferentiableAt ℝ E p)
    (vtime : ∀ q,time (V q)=1) (etime : ∀ q,time (E q)=0)
    (registration : nullEmbedJet Z p nullU=V p)
    (registration' : (lam p)⁻¹ • nullEmbedJet Z p nullV=E p)
    (h : carrierAlongTime g Z V p-carrierAlongEdge g Z E lam p=carrierAlpha lam p • V p) :
    carrierAlpha lam p=time (g.conn (Z p) (V p) (V p)-g.conn (Z p) (E p) (E p)) := by
  have hc (U : SheetChart→X) (hd : DifferentiableAt ℝ U p) (s : ℝ)
      (hs : ∀ q,time (U q)=s) (d : SheetChart) : time (nullEmbedJet U p d)=0 := by
    have h1 := time.hasFDerivAt.comp p hd.hasFDerivAt
    have h2 : (fun q => time (U q))=(fun _ : SheetChart => s) := funext hs
    have he := h1.fderiv
    rw [show time ∘ U = Function.const SheetChart s from h2,fderiv_const] at he
    exact (congrArg (fun L : SheetChart→L[ℝ] ℝ => L d) he).symm
  have h1 := hc V hV 1 vtime nullU
  have h2 := hc E hE 0 etime nullV
  have he := congrArg time h
  simp only [carrierAlongTime,carrierAlongEdge,nullEmbedCov,map_sub,map_add,map_smul,
    smul_eq_mul,h1,h2,zero_add,vtime,mul_one,registration] at he
  have h3 := congrArg (fun v => time (g.conn (Z p) v (E p))) registration'
  have hlin : g.conn (Z p) ((lam p)⁻¹ • nullEmbedJet Z p nullV)=
      (lam p)⁻¹ • g.conn (Z p) (nullEmbedJet Z p nullV) := map_smul _ _ _
  rw [hlin] at h3
  change time ((lam p)⁻¹ • g.conn (Z p) (nullEmbedJet Z p nullV) (E p))=
    time (g.conn (Z p) (E p) (E p)) at h3
  rw [map_smul,smul_eq_mul] at h3
  rw [h3] at he
  simpa only [map_sub] using he.symm

/-- Same lifted connection and gauge transport both null norms. This is a
linear homogeneous equation for each squared norm, due to genuine
orthogonality of the alternating-form force. -/
theorem original_carrier_null_norm_rate {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : NullTargetMetric W) (Z K : SheetChart→W) (p a : SheetChart)
    (hZ : DifferentiableAt ℝ Z p) (hK : DifferentiableAt ℝ K p)
    (α : ℝ) (force : W)
    (transport : nullEmbedCov M Z K p a=α • K p+force)
    (noWork : M.metric (Z p) (K p) force=0) :
    dR (fun q => M.metric (Z q) (K q) (K q)) p a=2*α*M.metric (Z p) (K p) (K p) := by
  rw [nullMetricPair_derivative M Z K K p a hZ hK hK,transport,
    M.symmetric (Z p) (α • K p+force) (K p)]
  simp only [map_add,map_smul,smul_eq_mul,noWork,add_zero]
  ring

/-- Removing the symmetric connection terms from the true advected
lifted equation gives the ordinary bracket, then both product projections. -/
theorem original_carrier_advected_bracket_as_ordinary_jets
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (M : NullTargetMetric W) (Z : SheetChart→W) (hZ : ContDiff ℝ 2 Z)
    (lam : SheetChart→ℝ) (hl : ContDiff ℝ 1 lam) (hp : ∀ q,0<lam q) (p : SheetChart) :
    let V := carrierTimeVelocity Z
    let E := carrierEdgeVelocity Z lam
    nullEmbedJet E p nullU-(lam p)⁻¹ • nullEmbedJet V p nullV=carrierAlpha lam p • E p := by
  intro V E
  have hm := original_carrier_advected_mixed_covariant M Z hZ lam hl hp p
  change nullEmbedJet E p nullU+M.conn (Z p) (V p) (E p) -
    (lam p)⁻¹ • (nullEmbedJet V p nullV+M.conn (Z p) (nullEmbedJet Z p nullV) (V p)) =
      carrierAlpha lam p • E p at hm
  have hs : (lam p)⁻¹ • M.conn (Z p) (nullEmbedJet Z p nullV) (V p)=
      M.conn (Z p) (E p) (V p) := by
    have hh : M.conn (Z p) ((lam p)⁻¹ • nullEmbedJet Z p nullV) =
        (lam p)⁻¹ • M.conn (Z p) (nullEmbedJet Z p nullV) := map_smul _ _ _
    exact (congrArg (fun L : W→L[ℝ] W => L (V p)) hh).symm
  rw [smul_add,hs,M.torsionFree (Z p) (E p) (V p)] at hm
  calc
    _ = nullEmbedJet E p nullU+M.conn (Z p) (V p) (E p) -
        ((lam p)⁻¹ • nullEmbedJet V p nullV + M.conn (Z p) (V p) (E p)) := by abel
    _ = _ := hm

/-- When the compact edge derivative is evolved as an independent variable,
subtracting its transported jet from the actual sheet jet leaves the source's
homogeneous consistency error `V(EY−D)=α(EY−D)`. -/
theorem original_carrier_internal_kinematic_discrepancy (EY D C : SheetChart→Y)
    (p : SheetChart) (L α : ℝ) (hE : DifferentiableAt ℝ EY p) (hD : DifferentiableAt ℝ D p)
    (sheet : nullEmbedJet EY p nullU-L • nullEmbedJet C p nullV=α • EY p)
    (evolved : nullEmbedJet D p nullU-L • nullEmbedJet C p nullV=α • D p) :
    nullEmbedJet (fun q => EY q-D q) p nullU=α • (EY p-D p) := by
  rw [smul_sub]
  change fderiv ℝ (fun q => EY q-D q) p nullU= _
  rw [fderiv_fun_sub hE hD]
  change nullEmbedJet EY p nullU-nullEmbedJet D p nullU=_
  calc
    _=(nullEmbedJet EY p nullU-L • nullEmbedJet C p nullV)-
      (nullEmbedJet D p nullU-L • nullEmbedJet C p nullV) := by abel
    _=_ := by rw [sheet,evolved]

#print axioms original_carrier_alpha_is_log_rate
#print axioms original_actual_carrier_horizontal_force
#print axioms original_actual_carrier_time_connection_rate
#print axioms original_carrier_null_norm_rate
#print axioms original_carrier_advected_bracket_as_ordinary_jets
#print axioms original_carrier_internal_kinematic_discrepancy
end SAQG.Gravity.AreaCarrier
