import Foundation.GaugedWZBox
import Foundation.GaugedWZCutVariation
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Matched induced data on two explicit opposite box faces.
Tangential currents are derived from equality of the actual
SU(3) face pullbacks and covariant connections, not postulated.
We restrict to one common rectangular chart and one common normal
coordinate; arbitrary seam reparametrizations are not covered. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev Face2 := Fin 2 → ℝ

noncomputable def faceLift (i : Fin 3) : Face2 →L[ℝ] Space3 :=
  (show Face2 →ₗ[ℝ] Space3 from
    { toFun := fun y => Fin.insertNth (α := fun _ : Fin 3 => ℝ) i 0 y
      map_add' y z := by
        ext j
        induction j using i.succAboveCases <;> simp
      map_smul' r y := by
        ext j
        induction j using i.succAboveCases <;> simp }).toContinuousLinearMap

theorem faceLift_apply (i : Fin 3) (y : Face2) : faceLift i y = Fin.insertNth i (0:ℝ) y := rfl

theorem faceEmbedding_derivative (i : Fin 3) (c : ℝ) (x : Face2) :
    HasFDerivAt (fun y : Face2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) i c y) (faceLift i) x := by
  have he : (fun y : Face2 => Fin.insertNth (α := fun _ : Fin 3 => ℝ) i c y) =
      fun y : Face2 => faceLift i y + c • spaceBasis i := by
    funext y j
    rw [faceLift_apply]
    induction j using i.succAboveCases <;> simp [spaceBasis,Pi.single_apply,Fin.succAbove_ne]
  rw [he]
  exact (faceLift i).hasFDerivAt.add_const (c • spaceBasis i)

theorem faceLift_recovers_tangent (i j : Fin 3) (h : j ≠ i) :
    faceLift i (spaceBasis j ∘ i.succAbove) = spaceBasis j := by
  rw [faceLift_apply]
  ext k
  induction k using i.succAboveCases <;> simp [spaceBasis,Pi.single_apply,h,Ne.symm h]

theorem face_axis_plus_one_ne (i : Fin 3) : i+1 ≠ i := by
  fin_cases i <;> decide

theorem face_axis_plus_two_ne (i : Fin 3) : i+2 ≠ i := by
  fin_cases i <;> decide

theorem faceIcc_uniqueDiffOn {a b : Face2} (h : ∀ i, a i < b i) :
    UniqueDiffOn ℝ (Icc a b) := by
  rw [← pi_univ_Icc]
  exact UniqueDiffOn.univ_pi (fun i => uniqueDiffOn_Icc (h i))

structure OppositeBoxCut where
  axis : Fin 3
  leftLower : Space3
  leftUpper : Space3
  rightLower : Space3
  rightUpper : Space3
  leftRegular : ∀ j, leftLower j < leftUpper j
  rightRegular : ∀ j, rightLower j < rightUpper j
  lowerMatch : leftLower ∘ axis.succAbove = rightLower ∘ axis.succAbove
  upperMatch : leftUpper ∘ axis.succAbove = rightUpper ∘ axis.succAbove

def OppositeBoxCut.patch (S : OppositeBoxCut) : Set Face2 :=
  Icc (S.leftLower ∘ S.axis.succAbove) (S.leftUpper ∘ S.axis.succAbove)

def OppositeBoxCut.leftFace (S : OppositeBoxCut) : Face2 → Space3 :=
  fun y => Fin.insertNth (α := fun _ : Fin 3 => ℝ) S.axis (S.leftUpper S.axis) y

def OppositeBoxCut.rightFace (S : OppositeBoxCut) : Face2 → Space3 :=
  fun y => Fin.insertNth (α := fun _ : Fin 3 => ℝ) S.axis (S.rightLower S.axis) y

def OppositeBoxCut.tangentT (S : OppositeBoxCut) : Space3 := spaceBasis (S.axis+1)
def OppositeBoxCut.tangentS (S : OppositeBoxCut) : Space3 := spaceBasis (S.axis+2)

structure MatchedInducedFaceData (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B : ChartConnection Space3) : Prop where
  field : EqOn (U.field ∘ S.leftFace) (V.field ∘ S.rightFace) S.patch
  connection : ∀ y ∈ S.patch, ∀ v : Face2,
    A (S.leftFace y) (faceLift S.axis v) = B (S.rightFace y) (faceLift S.axis v)

theorem matchedFace_dM (S : OppositeBoxCut) (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) {y : Face2} (hy : y ∈ S.patch) (v : Face2) :
    dM U.field (S.leftFace y) (faceLift S.axis v) =
      dM V.field (S.rightFace y) (faceLift S.axis v) := by
  have hU := (U.smooth.differentiable (by decide) (S.leftFace y)).hasFDerivAt
  have hV := (V.smooth.differentiable (by decide) (S.rightFace y)).hasFDerivAt
  have Hl : HasFDerivAt S.leftFace (faceLift S.axis) y := faceEmbedding_derivative S.axis _ y
  have Hr : HasFDerivAt S.rightFace (faceLift S.axis) y := faceEmbedding_derivative S.axis _ y
  have hl := (hU.comp y Hl).hasFDerivWithinAt (s := S.patch)
  have hr := (hV.comp y Hr).hasFDerivWithinAt (s := S.patch)
  have hood : UniqueDiffOn ℝ S.patch := faceIcc_uniqueDiffOn (fun j => S.leftRegular (S.axis.succAbove j))
  have he := (hood y hy).eq (hl.congr' h.field.symm hy) hr
  exact congrArg (fun f : Face2 →L[ℝ] Mat3 => f v) he

theorem matchedFace_currents (S : OppositeBoxCut) (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) {y : Face2} (hy : y ∈ S.patch) (v : Face2) :
    current U (S.leftFace y) (faceLift S.axis v) = current V (S.rightFace y) (faceLift S.axis v) ∧
    gaugeRightCurrent U (S.leftFace y) (faceLift S.axis v) =
      gaugeRightCurrent V (S.rightFace y) (faceLift S.axis v) ∧
    covariantCurrent A U (S.leftFace y) (faceLift S.axis v) =
      covariantCurrent B V (S.rightFace y) (faceLift S.axis v) := by
  have hval : U.field (S.leftFace y) = V.field (S.rightFace y) := h.field hy
  have hd := matchedFace_dM S U V A B h hy v
  have hA := h.connection y hy v
  refine ⟨?_,?_,?_⟩
  · simp only [current,invField,hval,hd]
  · simp only [gaugeRightCurrent,invField,hval,hd]
  · simp only [covariantCurrent,covD,invField,hval,hd,hA]

theorem matchedFace_tangentCurrents (S : OppositeBoxCut) (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) {y : Face2} (hy : y ∈ S.patch)
    (i : Fin 3) (hi : i ≠ S.axis) :
    current U (S.leftFace y) (spaceBasis i) = current V (S.rightFace y) (spaceBasis i) ∧
    gaugeRightCurrent U (S.leftFace y) (spaceBasis i) = gaugeRightCurrent V (S.rightFace y) (spaceBasis i) ∧
    covariantCurrent A U (S.leftFace y) (spaceBasis i) =
      covariantCurrent B V (S.rightFace y) (spaceBasis i) := by
  simpa only [faceLift_recovers_tangent S.axis i hi] using
    matchedFace_currents S U V A B h hy (spaceBasis i ∘ S.axis.succAbove)

theorem matchedFace_tangentConnection (S : OppositeBoxCut) (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) {y : Face2} (hy : y ∈ S.patch)
    (i : Fin 3) (hi : i ≠ S.axis) :
    A (S.leftFace y) (spaceBasis i) = B (S.rightFace y) (spaceBasis i) := by
  simpa only [faceLift_recovers_tangent S.axis i hi] using h.connection y hy (spaceBasis i ∘ S.axis.succAbove)

theorem matchedFace_compensator (S : OppositeBoxCut) (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) {y : Face2} (hy : y ∈ S.patch) :
    gaugeBoundaryCompensator U A S.tangentT S.tangentS (S.leftFace y) =
      gaugeBoundaryCompensator V B S.tangentT S.tangentS (S.rightFace y) := by
  have hl := matchedFace_tangentCurrents S U V A B h hy (S.axis+1) (face_axis_plus_one_ne _)
  have hr := matchedFace_tangentCurrents S U V A B h hy (S.axis+2) (face_axis_plus_two_ne _)
  have hAt := matchedFace_tangentConnection S U V A B h hy (S.axis+1) (face_axis_plus_one_ne _)
  have hAs := matchedFace_tangentConnection S U V A B h hy (S.axis+2) (face_axis_plus_two_ne _)
  have hval : U.field (S.leftFace y) = V.field (S.rightFace y) := h.field hy
  simp only [OppositeBoxCut.tangentT,OppositeBoxCut.tangentS,gaugeBoundaryCompensator,
    wedgeTrace,Pi.add_apply, adDirections,vectorAd,inverseGauge_invField, inverseGauge,
    invField,hval,hl.1,hl.2.1,hr.1,hr.2.1,hAt,hAs]

/-- Upper face gives positive and lower face negative raw flux,
exactly the occurrence of each in the previously verified box flux. -/
noncomputable def upperFaceFlux (F : BoxTwoForm) (a b : Space3) (i : Fin 3) : ℂ :=
  ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    F (spaceBasis (i+1)) (spaceBasis (i+2)) (Fin.insertNth i (b i) x)

noncomputable def lowerFaceFlux (F : BoxTwoForm) (a b : Space3) (i : Fin 3) : ℂ :=
  -(∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    F (spaceBasis (i+1)) (spaceBasis (i+2)) (Fin.insertNth i (a i) x))

theorem boxTwoFormFlux_as_faces (F : BoxTwoForm) (a b : Space3) :
    boxTwoFormFlux F a b = ∑ i : Fin 3, (upperFaceFlux F a b i + lowerFaceFlux F a b i) := by
  simp only [boxTwoFormFlux,upperFaceFlux,lowerFaceFlux,sub_eq_add_neg]

/-- Matched pullbacks on opposite faces cancel the real shared
boundary contribution, at equal external level/normalization. -/
theorem matchedFace_compensator_flux_cancel (S : OppositeBoxCut)
    (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) :
    upperFaceFlux (gaugeBoundaryCompensator U A) S.leftLower S.leftUpper S.axis +
      lowerFaceFlux (gaugeBoundaryCompensator V B) S.rightLower S.rightUpper S.axis = 0 := by
  have hpatch : Icc (S.rightLower ∘ S.axis.succAbove) (S.rightUpper ∘ S.axis.succAbove) = S.patch :=
    congrArg₂ Icc S.lowerMatch.symm S.upperMatch.symm
  have he :
      (∫ y in S.patch, gaugeBoundaryCompensator U A S.tangentT S.tangentS (S.leftFace y)) =
        ∫ y in S.patch, gaugeBoundaryCompensator V B S.tangentT S.tangentS (S.rightFace y) :=
    setIntegral_congr_fun measurableSet_Icc (fun y hy => matchedFace_compensator S U V A B h hy)
  change (∫ y in S.patch, gaugeBoundaryCompensator U A S.tangentT S.tangentS (S.leftFace y)) +
    -(∫ y in Icc (S.rightLower ∘ S.axis.succAbove) (S.rightUpper ∘ S.axis.succAbove),
        gaugeBoundaryCompensator V B S.tangentT S.tangentS (S.rightFace y)) = 0
  rw [hpatch,he,add_neg_cancel]

theorem matchedFace_affine (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B H K : ChartConnection Space3) (h : MatchedInducedFaceData S U V A B)
    (hh : ∀ y ∈ S.patch, ∀ v : Face2,
      H (S.leftFace y) (faceLift S.axis v) = K (S.rightFace y) (faceLift S.axis v)) (s : ℝ) :
    MatchedInducedFaceData S U V (affineConnection A H s) (affineConnection B K s) := by
  refine ⟨h.field,fun y hy v => ?_⟩
  simp only [affineConnection,h.connection y hy v,hh y hy v]

theorem matchedFace_diagonal_compensator_variation (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B H K : ChartConnection Space3) (h : MatchedInducedFaceData S U V A B)
    (hh : ∀ y ∈ S.patch, ∀ v : Face2,
      H (S.leftFace y) (faceLift S.axis v) = K (S.rightFace y) (faceLift S.axis v)) (w : ℝ) :
    HasDerivAt (fun s : ℝ => (-3*w) * ((
      upperFaceFlux (gaugeBoundaryCompensator U (affineConnection A H s)) S.leftLower S.leftUpper S.axis +
      lowerFaceFlux (gaugeBoundaryCompensator V (affineConnection B K s)) S.rightLower S.rightUpper S.axis)).re)
      0 0 := by
  have he : (fun s : ℝ => (-3*w) * ((
      upperFaceFlux (gaugeBoundaryCompensator U (affineConnection A H s)) S.leftLower S.leftUpper S.axis +
      lowerFaceFlux (gaugeBoundaryCompensator V (affineConnection B K s)) S.rightLower S.rightUpper S.axis)).re) =
      fun _ => (0:ℝ) := funext (fun s => by
        rw [matchedFace_compensator_flux_cancel S U V _ _ (matchedFace_affine S U V A B H K h hh s)]
        simp)
  rw [he]
  exact hasDerivAt_const 0 0

end SAQG.Foundation.WessZumino
