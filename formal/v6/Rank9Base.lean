import Quiet9Lab
import Gravity.MaterialNativeLabTangents
import Quantum.MaterialRankClosure

/-! The six quiet physical normals in the Cartesian/body chart. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Quantum.MaterialTwelveRows (nativeNormalBasis SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 2200
attribute [local irreducible] movingLaboratory movingU movingInv

def rankRef (p : ChartParameters) (y : ℝ) : Reference :=
  ⟨p.S0,p.d,p.κ,p.k,p.θ,p.a,p.b,p.η,y⟩

def rankNormal (p : ChartParameters) (y : ℝ) (j : Fin 6) : Tangent :=
  quietNativeToActual p.η y p.θ (nativeNormalBasis (rankRef p y) j)

def rankPairs : Fin 6 → MovingInput × MovingInput :=
  ![(d1,d1),(d3,d3),(d1,d3),(d2,d3),(d2,d2),(d1,d2)]

def rankMatrix (p : ChartParameters) (y : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => -2*targetPair p.κ (rankNormal p y j)
    (form p y (rankPairs i).1 (rankPairs i).2)

end
end SAQG.Sections.Gravity.MaterialGramConnection.Quiet9
