import Gravity.MaterialLiteralControlIdentities
import Gravity.MaterialMeasuredOffblockColumns

/-! The relative slip and compensated third control have the originally
claimed middle-frame and ambient vectors in the real offset chart. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange B0 slipR slipVector slip_transport phaseVector meridianVector)
open SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialExtrinsic (skewTraceless actual_off_skew_traceless)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1500000

private theorem off_reconstructed_by_two_entries (R : M3) (ho : Off R)
    (hs : Rᴴ = -R) : off (R 0 2) (R 1 2)=R := by
  have hr (i j : Fin 3) (h : lower i=lower j) : R i j=0 := ho i j h
  have h20 : R 2 0=-conj (R 0 2) := by
    have h : conj (R 0 2)=-(R 2 0) := congrArg (fun X : M3 => X 2 0) hs
    rw [←neg_neg (R 2 0),←h]
  have h21 : R 2 1=-conj (R 1 2) := by
    have h : conj (R 1 2)=-(R 2 1) := congrArg (fun X : M3 => X 2 1) hs
    rw [←neg_neg (R 2 1),←h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [off,hr (0:Fin 3) 0 rfl,hr (0:Fin 3) 1 rfl,hr (1:Fin 3) 0 rfl,
      hr (1:Fin 3) 1 rfl,hr (2:Fin 3) 2 rfl,h20,h21]

private theorem off_from_literal_read (R : M3) (ho : Off R) (hs : Rᴴ = -R) :
    offFromOffsets (offQuietOffset R)=R := by
  simpa [offFromOffsets,offQuietOffset,Complex.re_add_im] using
    off_reconstructed_by_two_entries R ho hs

private theorem reconstructed_spinor_off (u v : ℂ) :
    Off (off u v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [off,lower] at *

private theorem slipR_is_skew_and_off (p : ChartParameters) (y : ℝ) :
    Off (quietSlipR p y) ∧ (quietSlipR p y)ᴴ = -quietSlipR p y := by
  have ho : Off (J y) := by
    rw [actual_J_spinor]
    exact reconstructed_spinor_off _ _
  have hs : (J y)ᴴ = -J y := by
    rw [actual_J_spinor]
    exact (actual_off_skew_traceless _ _).1
  constructor
  · intro i j h
    simp [quietSlipR,Matrix.smul_apply,ho i j h]
  · rw [quietSlipR,real_smul_matrix,Matrix.conjTranspose_smul,hs]
    simp only [Complex.star_def,Complex.conj_ofReal,smul_neg,real_smul_matrix]

theorem literal_relative_slip_is_native (p : Reference) (η : ℝ) (hp : SourceRange p)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    offsetTangentLinear c (materialRingPoint p.y,0) (quietSlipOffset c p.y)=
      quietNativeToActual η p.y p.θ (slipVector p) := by
  dsimp only
  let c := physicalQuietParams p η
  have hB : B0 p≠0 := (equator_positive_radius p.S0 p.d hp.radius).ne'
  rw [actual_quiet_equator_full_offset _ _ _ hF]
  apply Prod.ext
  · funext i
    fin_cases i <;>
      simp [quietLaboratoryRate,quietSlipOffset,quietNativeToActual,slipVector,boostedTime,boostedLong,
        materialRingPoint,cx,cy,c,physicalQuietParams,B0] <;>
      field_simp [show B p.S0 p.d 0≠0 from hB] <;> ring
  · obtain ⟨ho,hs⟩ := slipR_is_skew_and_off c p.y
    have hr : offFromOffsets (quietSlipOffset c p.y)=quietSlipR c p.y := by
      let X := quietSlipR c p.y
      have h := off_reconstructed_by_two_entries X ho hs
      change off (↑(X 0 2).re+↑(X 0 2).im*Complex.I)
        (↑(X 1 2).re+↑(X 1 2).im*Complex.I)=X
      rw [Complex.re_add_im,Complex.re_add_im]
      exact h
    rw [hr]
    simp [quietNativeToActual,slipVector,slip_transport,quietSlipR,
      quietSlipOffset,EulerRight,EulerCore,Ad,E_zero,c,physicalQuietParams]

theorem literal_offblock_control_is_native (p : Reference) (η : ℝ) (R : M3)
    (ho : Off R) (hs : Rᴴ = -R)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    offsetTangentLinear c (materialRingPoint p.y,0) (offQuietOffset R)=
      quietNativeToActual η p.y p.θ ⟨0,0,0,0,0,R⟩ := by
  dsimp only
  rw [actual_quiet_equator_full_offset _ _ _ hF]
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [quietLaboratoryRate,offQuietOffset,quietNativeToActual,boostedTime,boostedLong]
  · rw [off_from_literal_read R ho hs]
    simp [offQuietOffset,quietNativeToActual,EulerRight,EulerCore,Ad,E_zero,physicalQuietParams]

#print axioms literal_relative_slip_is_native
#print axioms literal_offblock_control_is_native
end
end SAQG.Sections.Gravity.MaterialGramConnection
