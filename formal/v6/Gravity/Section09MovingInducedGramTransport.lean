import Gravity.Section09MovingFilledResponse
import Gravity.Section09HamiltonFullMovingRightInverse
import Gravity.Section09ForwardResidual

/-! Exact coordinate readback of the donor's compensated curve. The
changing immersion and the opposite coordinate motion define the
same filled output, including the unretreated mark. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Matrix Filter Set
open scoped Topology BigOperators ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Hamilton09
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local irreducible] targetPair

private def materialVelocityLinear (F : H→Laboratory) (U C : H→M3) (q : H) :
    H→ₗ[ℝ]Tangent where
  toFun u := targetVelocity F U C u q
  map_add' u v := targetVelocity_add F U C u v q
  map_smul' a u := by
    apply Prod.ext
    · funext i
      exact map_smul (fderiv ℝ (fun r=>F r i) q) a u
    · change C q*(fderiv ℝ U q (a • u))=a • (C q*(fderiv ℝ U q u))
      rw [map_smul,Matrix.mul_smul]

private theorem material_velocity_of_comp (F : H→Laboratory) (U C : H→M3)
    (φ : H→H) (q v : H)
    (hφ : DifferentiableAt ℝ φ q)
    (hF : ∀ i,DifferentiableAt ℝ (fun y=>F y i) (φ q))
    (hU : DifferentiableAt ℝ U (φ q)) :
    targetVelocity (F∘φ) (U∘φ) (C∘φ) v q=
      targetVelocity F U C (fderiv ℝ φ q v) (φ q) := by
  apply Prod.ext
  · funext i
    exact congrArg (fun A : H→L[ℝ]ℝ=>A v)
      (((hF i).hasFDerivAt).comp q hφ.hasFDerivAt).fderiv
  · change C (φ q)*fderiv ℝ (U∘φ) q v =
      C (φ q)*fderiv ℝ U (φ q) (fderiv ℝ φ q v)
    have D : fderiv ℝ (U∘φ) q =
        (fderiv ℝ U (φ q)).comp (fderiv ℝ φ q) :=
      (hU.hasFDerivAt.comp q hφ.hasFDerivAt).fderiv
    rw [D]
    rfl

private theorem weighted_pair_expansion (κ : ℝ) (V : Fin 4→Tangent) (a b : Fin 4→ℝ) :
    targetPair κ (∑ j,a j • V j) (∑ j,b j • V j)=
      ∑ i,∑ j,a i*b j*targetPair κ (V i) (V j) := by
  have first (c : Fin 4→ℝ) (W : Tangent) :
      targetPair κ (∑ j,c j • V j) W=∑ j,c j*targetPair κ (V j) W := by
    let L := targetLowering κ W
    have E (Z : Tangent) : L Z=targetPair κ Z W := rfl
    rw [←E,map_sum]
    exact Finset.sum_congr rfl (fun j _=>by rw [map_smul,E]; rfl)
  rw [first]
  apply Finset.sum_congr rfl
  intro i _
  rw [targetPair_symm κ (V i),first,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>by rw [targetPair_symm κ (V j) (V i),mul_assoc])

theorem original_moving_induced_gram_transport
    (κ : ℝ) (F : H→Laboratory) (U C : H→M3) (φ : H→H)
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) (i j : Fin 4)
    (hφ : DifferentiableAt ℝ φ q)
    (plane : RespectsMaterialCoordinatePlane φ d e q)
    (hF : ∀ k,DifferentiableAt ℝ (fun y=>F y k) (φ q))
    (hU : DifferentiableAt ℝ U (φ q)) :
    inducedGram κ (F∘φ) (U∘φ) (C∘φ) (d i) (d j) q =
      actualMaterialTensorPullback φ d e
        (fun y=>Matrix.of (fun a b=>inducedGram κ F U C (d a) (d b) y)) q i j := by
  let V := fun a : Fin 4=>targetVelocity F U C (d a) (φ q)
  let jφ := fun a b=>actualMaterialCoordinateJacobian φ d e q a b
  have E (a : Fin 4) : targetVelocity (F∘φ) (U∘φ) (C∘φ) (d a) q=∑ b,jφ b a • V b := by
    rw [material_velocity_of_comp F U C φ q (d a) hφ hF hU]
    change materialVelocityLinear F U C (φ q) (fderiv ℝ φ q (d a))=_
    rw [plane a,map_sum]
    exact Finset.sum_congr rfl (fun b _=>(materialVelocityLinear F U C (φ q)).map_smul (jφ b a) (d b))
  unfold inducedGram
  rw [E i,E j]
  exact weighted_pair_expansion κ V (fun a=>jφ a i) (fun a=>jφ a j)

#print axioms original_moving_induced_gram_transport
end SAQG.Sections.Gravity.MaterialGramConnection
