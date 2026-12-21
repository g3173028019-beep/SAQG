import S09Connection

/-! Differentiate the literal lower-jet mark remainder. The two decoded
connection terms include a mixed Hessian and cannot simply be dropped. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open scoped ContDiff
abbrev T := literalQuietTimeAxis
abbrev MI := MovingInput
abbrev MI2 := MovingInput × MovingInput

theorem along_sheet {x : Spacetime} (dy : MovingInput) (hi : dy.2=0)
    (P : MovingInput →L[ℝ] ℝ) (f : MI2 → MovingInput)
    (hf : DifferentiableAt ℝ f ((x,0),T))
    (hz : ∀ᶠ a in 𝓝 x, P (f ((a,0),T)) = 0) :
    P (fderiv ℝ f ((x,0),T) (dy,0)) = 0 := by
  have h : HasDerivAt (fun t : ℝ => (x,0) + t • dy) dy 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const dy).const_add ((x,0):MI)
  have E := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (h.prodMk (hasDerivAt_const _ T)) (by simp)
  have C := P.hasFDerivAt.comp_hasDerivAt 0 E
  have near : Tendsto (fun t : ℝ => x + t • dy.1) (𝓝 0) (𝓝 x) := by
    have g := (((hasDerivAt_id (0:ℝ)).smul_const dy.1).const_add x).continuousAt.tendsto
    simpa only [id_eq,zero_smul,add_zero] using g
  apply HasDerivAt.unique C
  apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [near.eventually hz] with t ht
  change P (f (((x,0):MI) + t • dy,T)) = 0
  rw [show ((x,0):MI) + t • dy = (x+t • dy.1,0) by
    apply Prod.ext; rfl; change (0:FieldOffsets)+t • dy.2 = 0; rw [hi,smul_zero,zero_add]]
  exact ht

variable (p : ChartParameters) (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
include ha hab

theorem gamma_silent (x : Spacetime) (h : field p (x,0))
    (hD : (offsetDecodedMatrix p (x,0)).det ≠ 0)
    (hp : AnalyticAt ℝ (actualCircularArcPhase p) (x,0))
    (P : MovingInput →L[ℝ] ℝ) (hw : P width = 0) (d : MovingInput) (hd : d.2 2=0) :
    P (Γ p ((x,0),T)) = 0 ∧ P (fderiv ℝ (Γ p) ((x,0),T) (0,d)) = 0 := by
  constructor
  · change P (liftLin p (x,0) (form p (x,0) T T)) = 0
    rw [gamma_width_lift p ha hab x h hD hp T (by simp [T,literalQuietTimeAxis,quietTimeWidthShift]),
      map_smul,hw,smul_zero]
  · rw [gamma_deriv p h hD,gamma_width_lift p ha hab x h hD hp d hd,
      map_smul,map_smul,hw,smul_zero,smul_zero]

theorem gamma_mixed_silent (x : Spacetime) (h : field p (x,0))
    (hD : (offsetDecodedMatrix p (x,0)).det ≠ 0)
    (hp : AnalyticAt ℝ (actualCircularArcPhase p) (x,0))
    (P : MovingInput →L[ℝ] ℝ) (hw : P width = 0)
    (dy d : MovingInput) (hi : dy.2=0) (hd : d.2 2=0) :
    P (fderiv ℝ (Γ p) ((x,0),T) (dy,0)) = 0 ∧
    P (fderiv ℝ (fderiv ℝ (Γ p)) ((x,0),T) (0,d) (dy,0)) = 0 := by
  let z : MI2 := ((x,0),T)
  have hΓ : AnalyticAt ℝ (Γ p) z := analytic_decodedConnectionCorrection p _ _ h hD
  have hnear : Tendsto (fun a : Spacetime => ((a,0):MI)) (𝓝 x) (𝓝 ((x,0):MI)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have all := hnear.eventually (h.eventually.and
    ((actual_decoded_matrix_unit_near p (x,0) h hD).and hp.eventually_analyticAt))
  constructor
  · apply along_sheet dy hi P _ hΓ.differentiableAt
    filter_upwards [all] with a H
    exact (gamma_silent p ha hab a H.1 H.2.1 H.2.2 P hw d hd).1
  · let ev : (MI2 →L[ℝ] MI) →L[ℝ] MI :=
      ContinuousLinearMap.applyₗ MI (RingHom.id ℝ) ((0,d):MI2)
    have evD := ev.hasFDerivAt.comp z hΓ.fderiv.differentiableAt.hasFDerivAt
    have k := along_sheet (x:=x) dy hi P _ evD.differentiableAt (by
      filter_upwards [all] with a H
      exact (gamma_silent p ha hab a H.1 H.2.1 H.2.2 P hw d hd).2)
    rw [evD.fderiv] at k
    have hs : ContDiffAt ℝ ω (Γ p) z := hΓ.contDiffAt
    rw [hs.isSymmSndFDerivAt_of_omega.eq (0,d) (dy,0)]
    exact k

theorem actual_remainder_first_jet (x : Spacetime) (h : field p (x,0))
    (hD : (offsetDecodedMatrix p (x,0)).det ≠ 0)
    (hp : AnalyticAt ℝ (actualCircularArcPhase p) (x,0))
    (dy d dy' : MovingInput) (hi : dy.2=0) (hd : d.2 2=0) (hi' : dy'.2 2=0)
    {v vy : ℝ → MovingInput} (v0 : v 0 = T) (vy0 : vy 0=0)
    (dv : HasDerivAt v d 0) (dvy : HasDerivAt vy dy' 0) :
    let L := fun e => localJetRemainder (movingActualMark p) (Γ p)
      ⟨(x,0),dy,0,v e,vy e⟩
    L 0 = 0 ∧ HasDerivAt L 0 0 := by
  intro L
  let z : MI2 := ((x,0),T)
  let a : MI2 := ((x,0),dy)
  let P := covectorP (movingActualMark p) a
  let S := covectorS (movingActualMark p) a
  have S0 := gamma_silent p ha hab x h hD hp S (widthS p ha hab a) d hd
  have P0 := gamma_silent p ha hab x h hD hp P (widthP p ha hab a) dy' hi'
  have P1 := gamma_mixed_silent p ha hab x h hD hp P (widthP p ha hab a) dy d hi hd
  have H := hessian_silent p ha hab a (dv.prodMk dvy) (by simp [v0,vy0,T])
  have hΓ : AnalyticAt ℝ (Γ p) z := analytic_decodedConnectionCorrection p _ _ h hD
  have A := (hasDerivAt_const _ ((x,0):MI)).prodMk dv
  have B := (hasDerivAt_const _ dy).prodMk dvy
  have e : z = ((x,0),v 0) := by simp [z,v0]
  have D₁ := hΓ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 A e
  have D₂ := hΓ.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 A e
  have S₁ := S.hasFDerivAt.comp_hasDerivAt 0 D₁
  have P₁ := P.hasFDerivAt.comp_hasDerivAt 0 (D₂.clm_apply B)
  constructor
  · change fderiv ℝ (fderiv ℝ (movingActualMark p)) a (v 0,vy 0) (v 0,vy 0) -
      S (Γ p ((x,0),v 0)) - P (fderiv ℝ (Γ p) ((x,0),v 0) (dy,vy 0)) = 0
    rw [H.1,v0,vy0,S0.1,P1.1,sub_zero,sub_zero]
  · have D := (H.2.sub S₁).sub P₁
    simp only [Function.comp_def,z,v0,vy0,map_add,S0.2,P1.2,P0.2,zero_add,sub_zero] at D
    exact D

#print axioms actual_remainder_first_jet
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
