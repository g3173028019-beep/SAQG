import Foundation.LocalCompactFieldVariation

/-! Links the local Noether field variation to the same parameter
variation and face flux already verified for boxWZ. The connection
is genuinely fixed along the homotopy coordinate. An on-shell
current-divergence corollary is not a Cauchy propagation theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

def frozenBoxConnection (A : ChartConnection Space3) : ChartConnection VariationChart :=
  fun p a => A p.2 a.2

theorem frozenBoxConnection_differentiable (A : ChartConnection Space3)
    (r : ℝ) (x p : Space3) (hp : DifferentiableAt ℝ (fun y => A y p) x) :
    DifferentiableAt ℝ (fun y => frozenBoxConnection A y (0,p)) (r,x) := by
  let L := ContinuousLinearMap.snd ℝ ℝ Space3
  change DifferentiableAt ℝ ((fun y : Space3 => A y p) ∘ L) (r,x)
  exact hp.comp (r,x) L.differentiableAt

theorem frozenBoxConnection_fixed_parameter (A : ChartConnection Space3)
    (r : ℝ) (x p : Space3) (hp : DifferentiableAt ℝ (fun y => A y p) x) :
    dM (fun y => frozenBoxConnection A y (0,p)) (r,x) variationBasis = 0 := by
  let L := ContinuousLinearMap.snd ℝ ℝ Space3
  have hL : HasFDerivAt Prod.snd L (r,x) := L.hasFDerivAt
  change fderiv ℝ ((fun y => A y p) ∘ Prod.snd) (r,x) variationBasis = 0
  rw [(hp.hasFDerivAt.comp (r,x) hL).fderiv]
  change fderiv ℝ (fun y => A y p) x 0 = 0
  exact map_zero _

/-- The compact-field coefficient in the Ward identity is the
coefficient of the actual kinetic variation plus the checked
box-WZ face variation and connection correction, modulo the two
explicit retained tangential derivatives. -/
theorem localCompact_on_checked_boxFace (U : SmoothSU3 VariationChart)
    (A : ChartConnection Space3) (c : Sym2 ℝ) (w r : ℝ) (i : Fin 3) (x : Space3)
    (hA : ∀ p, DifferentiableAt ℝ (fun y => A y p) x) :
    let At := frozenBoxConnection A
    let a := liftBasis (i+1)
    let b := liftBasis (i+2)
    let p : VariationChart := (r,x)
    dR (fun y => compactKineticDensity c (covariantCurrent At U y a) (covariantCurrent At U y b))
        p variationBasis +
      w * (3 * faceCurrent U r i x - 3 * dC (gaugeBoundaryCompensator U At a b) p variationBasis).re =
        cutTracePair (localCompactFieldCoefficient U At c w p a b) (current U p variationBasis) +
          localKineticFieldTangentDivergence U At c p variationBasis a b +
          (3*w)*(faceWZCornerExterior U At variationBasis a b p).re := by
  exact localCompact_field_variation U (frozenBoxConnection A) c w (r,x) variationBasis
    (liftBasis (i+1)) (liftBasis (i+2))
    (frozenBoxConnection_differentiable A r x _ (hA _))
    (frozenBoxConnection_differentiable A r x _ (hA _))
    (frozenBoxConnection_fixed_parameter A r x _ (hA _))
    (frozenBoxConnection_fixed_parameter A r x _ (hA _))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A supplied on-shell compact equation implies local covariant
conservation of the kinetic-plus-topological connection source.
There is no assertion of existence of solutions, propagation of a
constraint from an initial cut, or cancellation of endpoint sources. -/
theorem localConnection_conserved_onShell (U : SmoothSU3 E) (A : ChartConnection E)
    (c : Sym2 ℝ) (w : ℝ) (x a b : E)
    (ha : DifferentiableAt ℝ (fun y => A y a) x) (hb : DifferentiableAt ℝ (fun y => A y b) x)
    (he : localCompactFieldCoefficient U A c w x a b = 0) :
    covD A (fun y => localFaceCharge U A c w a b y) x a +
      covD A (fun y => localFaceCharge U A (swapFaceCoefficients c) (-w) b a y) x b = 0 := by
  simpa [he,vectorAd] using localConnectionWard_identity U A c w x a b ha hb

end SAQG.Foundation.WessZumino
