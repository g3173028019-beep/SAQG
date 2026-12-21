import Gravity.MaterialCKQuietTimeSecondForm

/-! §9. The same quiet translations in the actual mark kill both Hessian
slots and the differentiated angular P row. No residual is assumed. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

section Invariance
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem flat (f : E → F) (v : E) (h : ∀ x (t : ℝ), f (x + t • v) = f x) (x : E) :
    fderiv ℝ f x v = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)
    change HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 at hh
    rw [show (fun t : ℝ => f (x + t • v)) = fun _ => f x from funext (h x)] at hh
    exact hh.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

theorem flat_first (f : E → F) (v : E) (h : ∀ x (t : ℝ), f (x + t • v) = f x) (x : E) :
    fderiv ℝ (fderiv ℝ f) x v = 0 := by
  apply flat
  intro z t
  rw [← fderiv_comp_add_right]
  congr 1
  funext u
  exact h u t

theorem flat_apply (f : E → (E →L[ℝ] F)) (v : E) (h : ∀ x, f x v = 0) (x u : E) :
    fderiv ℝ f x u v = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.applyₗ F (RingHom.id ℝ) v
    have e := (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have z : ev ∘ f = fun _ => 0 := funext h
    simp only [z, fderiv_fun_const] at e
    exact (congrArg (fun L : E →L[ℝ] F => L u) e.symm)
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
end Invariance

def width : MovingInput := quietTimeWidthShift 0 1

theorem widthScale (r : ℝ) : r • width = quietTimeWidthShift 0 r := by
  simp [width,quietTimeWidthShift]
  funext i
  by_cases h : i = 2 <;> simp [h]

theorem widthOffset : width = offsetDirection (Pi.single (2:Fin 13) 1) := rfl

theorem timeScale (t : ℝ) : t • literalQuietTimeAxis = quietTimeWidthShift t 0 := by
  simp [literalQuietTimeAxis,quietTimeWidthShift]

variable (p : ChartParameters) (ha : p.a ≠ 0) (hab : p.a^2+p.b^2=1)
include ha hab

theorem timeFlat (z : MovingInput × MovingInput) (t : ℝ) :
    movingActualMark p (z + t • (literalQuietTimeAxis, (0 : MovingInput))) =
      movingActualMark p z := by
  change movingActualMark p (z.1 + t • literalQuietTimeAxis,z.2+t • (0:MovingInput)) = _
  rw [timeScale,smul_zero,add_zero]
  exact actual_quiet_time_width_mark_invariant p t 0 z.1 z.2 ha hab

theorem widthU (q : MovingInput) : fderiv ℝ (movingU p) q width = 0 := by
  apply flat
  intro z r
  rw [widthScale]
  exact (actual_quiet_time_width_shift_preserves_mark_inputs p 0 r z ha hab).2.2.2.1

theorem widthP (z : MovingInput × MovingInput) :
    covectorP (movingActualMark p) z width = 0 := by
  have hA : ∀ q, fderiv ℝ movingAzimuth q width = 0 := by
    apply flat
    intro q r
    rw [widthScale]
    exact (actual_quiet_time_width_shift_preserves_mark_inputs p 0 r q ha hab).2.1
  change fderiv ℝ (movingActualMark p) z (0,width) = 0
  apply flat
  intro u r
  change movingActualMark p (u.1+r • (0:MovingInput), u.2+r • width) = _
  rw [smul_zero, add_zero]
  unfold movingActualMark actualJetMark lieRate directionalRate
  simp only [map_add,map_smul,hA,widthU p ha hab,smul_zero,add_zero]

theorem widthS (z : MovingInput × MovingInput) :
    covectorS (movingActualMark p) z width = 0 := by
  change fderiv ℝ (movingActualMark p) z (width,0) = 0
  apply flat
  intro u r
  change movingActualMark p (u.1+r • width, u.2+r • (0:MovingInput)) = _
  rw [widthScale,smul_zero,add_zero]
  exact actual_quiet_time_width_mark_invariant p 0 r u.1 u.2 ha hab

theorem widthQ (j : LowerAngularJet MovingInput) :
    localJetQ (movingActualMark p) j width = 0 := by
  let f := covectorP (movingActualMark p)
  have h : fderiv ℝ f (j.q,j.qy) (j.qy,j.qyy) width = 0 := by
    by_cases hd : DifferentiableAt ℝ f (j.q,j.qy)
    · let ev : (MovingInput →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) width
      have e := (ev.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
      have z : ev ∘ f = fun _ => 0 := funext (widthP p ha hab)
      simp only [z, fderiv_fun_const] at e
      exact (congrArg (fun L : (MovingInput × MovingInput) →L[ℝ] ℝ => L (j.qy,j.qyy)) e.symm)
    · rw [fderiv_zero_of_not_differentiableAt hd]; rfl
  change covectorS (movingActualMark p) (j.q,j.qy) width -
    fderiv ℝ f (j.q,j.qy) (j.qy,j.qyy) width = 0
  rw [widthS p ha hab,h,sub_zero]

theorem hessian_silent (z : MovingInput × MovingInput) {v : ℝ → MovingInput × MovingInput}
    {u : MovingInput × MovingInput} (h : HasDerivAt v u 0) (h0 : v 0 = (literalQuietTimeAxis,0)) :
    let H := fderiv ℝ (fderiv ℝ (movingActualMark p)) z
    H (v 0) (v 0) = 0 ∧ HasDerivAt (fun e => H (v e) (v e)) 0 0 := by
  intro H
  have f : H (v 0) = 0 := h0.symm ▸ flat_first _ _ (timeFlat p ha hab) z
  have g : H u (v 0) = 0 := by
    rw [h0]
    exact flat_apply _ _ (flat _ _ (timeFlat p ha hab)) _ _
  have d := (H.hasFDerivAt.comp_hasDerivAt 0 h).clm_apply h
  refine ⟨by rw [f]; rfl, ?_⟩
  simpa only [Function.comp_def,g,f,show (0 : (MovingInput × MovingInput) →L[ℝ] ℝ) u = 0 from rfl,zero_add,add_zero] using d

#print axioms widthQ
#print axioms hessian_silent
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
