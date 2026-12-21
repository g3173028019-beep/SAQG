import Foundation.VariableStripSeam

/-! The WZ-plus-variable-metric source of two truly sewn strips
propagates its summed charge, with explicit exterior and frame
conditions. The internal cancellation is the actual source match
from the preceding module, not asserted by initial neutrality. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

variable {K : ℝ → Mat3}

noncomputable def sewnPairCharge (L R : JoinedColorStrip K) (t : ℝ) : Mat3 :=
  L.charge t + R.charge t

theorem sewnPairCharge_derivative (L R : JoinedColorStrip K) (t : ℝ) :
    HasDerivAt (sewnPairCharge L R)
      (-(L.leftOut t+R.rightOut t) - (L.rightOut t+R.leftOut t) -
        (L.frameResidue t+R.frameResidue t) - comm (K t) (sewnPairCharge L R t)) t := by
  have hOut (D : JoinedColorStrip K) :
      -D.toEndpoint t-D.toExterior t = -D.leftOut t-D.rightOut t := by
    linear_combination (norm := abel) -(D.outward_partition t)
  have hL := L.charge_derivative t
  have hR := R.charge_derivative t
  rw [hOut L] at hL
  rw [hOut R] at hR
  have h := hL.add hR
  unfold sewnPairCharge
  rw [comm_add_right_noether]
  convert h using 1 <;> abel

theorem sewnPairCharge_zero_persists (L R : JoinedColorStrip K)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (hExternal : ∀ t, L.leftOut t+R.rightOut t = 0)
    (hSeam : ∀ t, L.rightOut t+R.leftOut t = 0)
    (hFrameResidue : ∀ t, L.frameResidue t+R.frameResidue t = 0)
    (t₀ t : ℝ) (h₀ : sewnPairCharge L R t₀ = 0) :
    sewnPairCharge L R t = 0 := by
  let Q := sewnPairCharge L R
  have hQ (s : ℝ) : HasDerivAt Q (-comm (K s) (Q s)) s := by
    have h := sewnPairCharge_derivative L R s
    rw [hExternal s,hSeam s,hFrameResidue s,neg_zero,sub_zero,sub_zero,zero_sub] at h
    exact h
  have hd : Differentiable ℝ (fun s => vectorAd G s (Q s)) :=
    fun s => vectorAd_differentiable G (hQ s).differentiableAt
  have he : vectorAd G t (Q t) = vectorAd G t₀ (Q t₀) := by
    apply is_const_of_deriv_eq_zero hd _ t t₀
    intro s
    rw [← fderiv_apply_one_eq_deriv]
    change dM (fun y => vectorAd G y (Q y)) s 1 = 0
    have hD : dM Q s 1 = -comm (K s) (Q s) := by
      rw [dM,fderiv_apply_one_eq_deriv,(hQ s).deriv]
    rw [vectorAd_derivative G Q s 1 (hQ s).differentiableAt,hD,hG s,
      vectorAd_neg,← vectorAd_comm,neg_add_cancel]
  rw [show Q t₀ = 0 from h₀,show vectorAd G t₀ 0 = 0 by simp [vectorAd]] at he
  calc
    Q t = vectorAd (inverseGauge G) t (vectorAd G t (Q t)) :=
      (vectorAd_inverse_cancel' G t _).symm
    _ = 0 := by rw [he]; simp [vectorAd]

/-- A real flux test from the source, not an unconstrained pair of
assumed equal flux values. The external and curvature/frame
conditions are deliberately independent. -/
theorem actualVariableSewnPairCharge_zero_persists (L R : JoinedColorStrip K)
    (U V : SmoothSU3 StripPoint) (A B : ChartConnection StripPoint)
    (C D : C1FaceCoefficients StripPoint) (w : ℝ)
    (hL : L.j = actualVariableStripFlux U A C w) (hR : R.j = actualVariableStripFlux V B D w)
    (G : SmoothSU3 ℝ) (hG : IsSharedTimeTransport G K)
    (hTrace : ∀ t, U.field (t,L.right) = V.field (t,R.left))
    (hA : ∀ t, A (t,L.right) stripTime = B (t,R.left) stripTime)
    (hC : ∀ t, C.form (t,L.right) = D.form (t,R.left))
    (hClosed : ∀ t, L.frame.field (t,L.right) = R.frame.field (t,R.left))
    (hNormal : ∀ t, covariantCurrent A U (t,L.right) stripSpace =
      covariantCurrent B V (t,R.left) stripSpace)
    (hExternal : ∀ t, L.leftOut t+R.rightOut t = 0)
    (hFrameResidue : ∀ t, L.frameResidue t+R.frameResidue t = 0)
    (t₀ t : ℝ) (h₀ : sewnPairCharge L R t₀ = 0) : sewnPairCharge L R t = 0 := by
  apply sewnPairCharge_zero_persists L R G hG hExternal _ hFrameResidue t₀ t h₀
  intro s
  unfold JoinedColorStrip.rightOut JoinedColorStrip.leftOut
  rw [hL,hR,← sub_eq_add_neg]
  exact variableStripSeam_matched_flux_cancel U V L.frame R.frame A B C D w w L.right R.left s
    hTrace (hA s) (hClosed s) (hC s) rfl (hNormal s)

theorem stripEnd_dM_of_sharedChart (U W : SmoothSU3 StripPoint) (r t : ℝ) (a : StripPoint)
    (hChart : U.field = W.field ∘ (fun y : StripPoint => y-(0,r))) :
    dM U.field (t,r) a = dM W.field (t,0) a := by
  let L := fun y : StripPoint => y-(0,r)
  have hL : HasFDerivAt L (ContinuousLinearMap.id ℝ StripPoint) (t,r) :=
    (hasFDerivAt_id (t,r)).sub_const _
  have hw := (W.smooth.differentiable (by decide) (L (t,r))).hasFDerivAt.comp (t,r) hL
  rw [dM,show U.field = W.field ∘ L from hChart,hw.fderiv]
  change dM W.field (t-0,r-r) a = _
  simp

/-- An actual common C² chart, restricted by the two end translations,
supplies the normal compact data. Mere agreement of the seam trace
was deliberately insufficient in the flux jump theorem. -/
theorem stripSeam_normalCurrent_eq_of_sharedChart (U V W : SmoothSU3 StripPoint)
    (A B : ChartConnection StripPoint) (r l t : ℝ)
    (hL : U.field = W.field ∘ (fun y : StripPoint => y-(0,r)))
    (hR : V.field = W.field ∘ (fun y : StripPoint => y-(0,l)))
    (hA : A (t,r) stripSpace = B (t,l) stripSpace) :
    covariantCurrent A U (t,r) stripSpace = covariantCurrent B V (t,l) stripSpace := by
  have h₁ : U.field (t,r) = W.field (t,0) := by
    rw [hL]; change W.field (t-0,r-r) = _; simp
  have h₂ : V.field (t,l) = W.field (t,0) := by
    rw [hR]; change W.field (t-0,l-l) = _; simp
  rw [covariantCurrent_split,covariantCurrent_split]
  unfold current invField
  rw [h₁,h₂,stripEnd_dM_of_sharedChart U W r t stripSpace hL,
    stripEnd_dM_of_sharedChart V W l t stripSpace hR,hA]

end SAQG.Foundation.WessZumino
