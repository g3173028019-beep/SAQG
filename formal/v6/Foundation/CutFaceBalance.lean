import Foundation.CutDiagonalGauss

/-! Opposite-face WZ cancellations do not automatically cancel
positive kinetic owners. After the common SU(3)/connection
pullbacks have been matched, the actual two-owner diagonal test
has exactly the residual kinetic source. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem matchedFace_compensator_weighted_residual (S : OppositeBoxCut)
    (U V : SmoothSU3 Space3) (A B : ChartConnection Space3)
    (h : MatchedInducedFaceData S U V A B) (wL wR : ℂ) :
    wL * upperFaceFlux (gaugeBoundaryCompensator U A) S.leftLower S.leftUpper S.axis +
      wR * lowerFaceFlux (gaugeBoundaryCompensator V B) S.rightLower S.rightUpper S.axis =
        (wL-wR)*upperFaceFlux (gaugeBoundaryCompensator U A) S.leftLower S.leftUpper S.axis := by
  have h' := matchedFace_compensator_flux_cancel S U V A B h
  rw [eq_neg_of_add_eq_zero_right h']
  ring

theorem matchedFace_compensatorCurrent (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B : ChartConnection Space3) (h : MatchedInducedFaceData S U V A B)
    {y : Face2} (hy : y ∈ S.patch) :
    compensatorConnectionCurrent U A (S.leftFace y) S.tangentS =
      compensatorConnectionCurrent V B (S.rightFace y) S.tangentS := by
  have hj := (matchedFace_tangentCurrents S U V A B h hy (S.axis+2) (face_axis_plus_two_ne _)).2.2
  have hv : U.field (S.leftFace y) = V.field (S.rightFace y) := h.field hy
  rw [compensatorConnectionCurrent_covariant_sum,compensatorConnectionCurrent_covariant_sum]
  change covariantCurrent A U (S.leftFace y) (spaceBasis (S.axis+2)) +
      vectorAd U (S.leftFace y) (covariantCurrent A U (S.leftFace y) (spaceBasis (S.axis+2))) =
    covariantCurrent B V (S.rightFace y) (spaceBasis (S.axis+2)) +
      vectorAd V (S.rightFace y) (covariantCurrent B V (S.rightFace y) (spaceBasis (S.axis+2)))
  simp only [hj,vectorAd,invField,hv]

noncomputable def cutTimeSelector (S : OppositeBoxCut) : Space3 →ₗ[ℝ] ℝ where
  toFun f := f (S.axis+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cutTimeSelector_t (S : OppositeBoxCut) : cutTimeSelector S S.tangentT = 1 := by
  simp [cutTimeSelector,OppositeBoxCut.tangentT,spaceBasis]

theorem cutTimeSelector_s (S : OppositeBoxCut) : cutTimeSelector S S.tangentS = 0 := by
  have h : S.axis+1 ≠ S.axis+2 := by
    generalize S.axis = i
    fin_cases i <;> decide
  simp [cutTimeSelector,OppositeBoxCut.tangentS,spaceBasis,Pi.single_apply,h,Ne.symm h]

noncomputable def leftCutOwner (S : OppositeBoxCut) (U : SmoothSU3 Space3)
    (A : SpecialUnitaryConnection Space3) (c : Sym2 ℝ) (w : ℝ) (y : Face2) : DiagonalCutOwner where
  field := U
  connection := A
  kineticCoefficients := c
  orientedWZ := w
  tDir := S.tangentT
  sDir := S.tangentS
  x := S.leftFace y
  timeTest := cutTimeSelector S
  timeTest_t := cutTimeSelector_t S
  timeTest_s := cutTimeSelector_s S

noncomputable def rightCutOwner (S : OppositeBoxCut) (U : SmoothSU3 Space3)
    (A : SpecialUnitaryConnection Space3) (c : Sym2 ℝ) (w : ℝ) (y : Face2) : DiagonalCutOwner where
  field := U
  connection := A
  kineticCoefficients := c
  orientedWZ := -w
  tDir := S.tangentT
  sDir := S.tangentS
  x := S.rightFace y
  timeTest := cutTimeSelector S
  timeTest_t := cutTimeSelector_t S
  timeTest_s := cutTimeSelector_s S

noncomputable def twoFaceKineticNet (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B : SpecialUnitaryConnection Space3) (c d : Sym2 ℝ) (y : Face2) : Mat3 :=
  kineticFaceCharge U A.chart c S.tangentT S.tangentS (S.leftFace y) +
    kineticFaceCharge V B.chart d S.tangentT S.tangentS (S.rightFace y)

theorem matchedFace_owner_sources (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B : SpecialUnitaryConnection Space3) (c d : Sym2 ℝ) (w : ℝ)
    (h : MatchedInducedFaceData S U V A.chart B.chart) {y : Face2} (hy : y ∈ S.patch) :
    (leftCutOwner S U A c w y).source + (rightCutOwner S V B d w y).source =
      twoFaceKineticNet S U V A B c d y := by
  unfold DiagonalCutOwner.source leftCutOwner rightCutOwner localFaceCharge twoFaceKineticNet
  dsimp only
  rw [matchedFace_compensatorCurrent S U V A.chart B.chart h hy,mul_neg,neg_smul]
  abel

/-- Same diagonal time-connection test on both actual owner faces.
The opposite WZ contributions cancel; independently measured
kinetic owners need not cancel unless the cut balance is satisfied. -/
theorem matchedFace_diagonal_kinetic_residual (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B : SpecialUnitaryConnection Space3) (c d : Sym2 ℝ) (w : ℝ)
    (h : MatchedInducedFaceData S U V A.chart B.chart) {y : Face2} (hy : y ∈ S.patch) (H : Mat3) :
    HasDerivAt (fun s : ℝ => (leftCutOwner S U A c w y).density H s +
      (rightCutOwner S V B d w y).density H s)
      (cutTracePair (twoFaceKineticNet S U V A B c d y) H) 0 := by
  rw [← matchedFace_owner_sources S U V A B c d w h hy,cutTracePair_add_left]
  exact ((leftCutOwner S U A c w y).independent_variation H).add
    ((rightCutOwner S V B d w y).independent_variation H)

theorem matchedFace_diagonal_balance_iff (S : OppositeBoxCut) (U V : SmoothSU3 Space3)
    (A B : SpecialUnitaryConnection Space3) (c d : Sym2 ℝ) (w : ℝ)
    (h : MatchedInducedFaceData S U V A.chart B.chart) {y : Face2} (hy : y ∈ S.patch) :
    (∀ H : Mat3, H ∈ su3SourceSpace → HasDerivAt (fun s : ℝ =>
      (leftCutOwner S U A c w y).density H s + (rightCutOwner S V B d w y).density H s) 0 0) ↔
      twoFaceKineticNet S U V A B c d y = 0 := by
  constructor
  · intro hD
    let Q := twoFaceKineticNet S U V A B c d y
    have hQ : Q ∈ su3SourceSpace := su3SourceSpace.add_mem
      (kineticFaceCharge_mem_su3SourceSpace U A c S.tangentT S.tangentS (S.leftFace y))
      (kineticFaceCharge_mem_su3SourceSpace V B d S.tangentT S.tangentS (S.rightFace y))
    have he := (matchedFace_diagonal_kinetic_residual S U V A B c d w h hy Q).unique (hD Q hQ)
    exact cutTracePair_self_zero_of_su3 hQ he
  · intro hQ H _
    simpa [hQ,cutTracePair] using matchedFace_diagonal_kinetic_residual S U V A B c d w h hy H

end SAQG.Foundation.WessZumino
