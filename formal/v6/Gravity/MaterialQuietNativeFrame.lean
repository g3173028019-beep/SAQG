import Gravity.MaterialQuietOffsetGram
import Quantum.MaterialTwelveRows

/-! Exact isometry between the manuscript's quiet unboosted native frame
and the Cartesian/body frame of the literal moving chart. -/
open Matrix
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (Vector)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 820000

def boostedTime (η : ℝ) (V : Vector) : ℝ :=
  Real.cosh η*V.time+Real.sinh η*V.longitudinal
def boostedLong (η : ℝ) (V : Vector) : ℝ :=
  Real.sinh η*V.time+Real.cosh η*V.longitudinal

/-- The arc tangent at ell=0 is the width-axis direction of the actual
circular laboratory arc; the normal is the other Cartesian arc coordinate.
Rotate the polar plane and conjugate the middle compact frame to U⁻¹dU. -/
def quietNativeToActual (η y θ : ℝ) (V : Vector) : Tangent :=
  (![boostedTime η V,V.arcNormal,boostedLong η V,
      V.radial*Real.cos y-V.azimuthal*Real.sin y,
      V.radial*Real.sin y+V.azimuthal*Real.cos y],
    GInv 0 θ 0*V.compact*G 0 θ 0)

theorem quiet_native_to_actual_isometry (κ η y θ : ℝ) (U V : Vector) :
    targetPair κ (quietNativeToActual η y θ U) (quietNativeToActual η y θ V)=
      SAQG.Quantum.MaterialTwelveRows.targetPair κ U V := by
  have hC := pair_conjugation κ (GInv 0 θ 0) (G 0 θ 0) U.compact V.compact (G_inverse 0 θ 0)
  have hL := SAQG.Quantum.MaterialTwelveRows.unboosted_arc_isometry κ η U V
  dsimp only at hL
  unfold targetPair laboratoryPair quietNativeToActual
  change -(boostedTime η U*boostedTime η V)+U.arcNormal*V.arcNormal+
    boostedLong η U*boostedLong η V+
    (U.radial*Real.cos y-U.azimuthal*Real.sin y)*(V.radial*Real.cos y-V.azimuthal*Real.sin y)+
    (U.radial*Real.sin y+U.azimuthal*Real.cos y)*(V.radial*Real.sin y+V.azimuthal*Real.cos y)+
    pair κ (GInv 0 θ 0*U.compact*G 0 θ 0) (GInv 0 θ 0*V.compact*G 0 θ 0)=_
  rw [hC,←hL]
  unfold boostedTime boostedLong
  linear_combination (U.radial*V.radial+U.azimuthal*V.azimuthal)*Real.sin_sq_add_cos_sq y

def materialRingPoint (y : ℝ) : Spacetime := (0,0,0,y)

def nativeLabOffset (p : ChartParameters) (V : Vector) : FieldOffsets :=
  ![boostedTime p.η V,boostedLong p.η V,V.arcNormal,V.radial,V.azimuthal/(B p.S0 p.d 0),
    0,0,0,0,0,0,0,0]

theorem quiet_native_lab_frame_is_literal (p : ChartParameters) (y : ℝ) (V : Vector)
    (hB : B p.S0 p.d 0≠0) :
    quietLaboratoryRate p (materialRingPoint y) (nativeLabOffset p V)=
      (quietNativeToActual p.η y p.θ V).1 := by
  have hf : f p.S0 p.d 0=0 := by simp [f]
  have hz : Z p.S0 p.d 0=0 := by simp [Z]
  have hArc : arcSource p ((0,0,0,y),0)=0 := by
    simp [arcSource,materialRingPoint,ct,cx,cz,hf,hz]
  funext j
  fin_cases j <;>
    simp [quietLaboratoryRate,quietNativeToActual,nativeLabOffset,materialRingPoint,hArc,cx,cy] <;>
    field_simp [hB] <;> ring

#print axioms quiet_native_to_actual_isometry
#print axioms quiet_native_lab_frame_is_literal

end
end SAQG.Sections.Gravity.MaterialGramConnection

