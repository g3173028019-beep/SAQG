import CK.TemporalJointPhysicalRawRows

/-! Reindex only the passive preparation coordinates of the same CK
history: keep epsilon and the two selected visiting controls fixed
and vary delta. The existing native analytic tensor readout therefore
supplies exactly the two continuity inputs of RingFinal9.compact_tilt. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialExterior
open SAQG.AnalyticCK SAQG.Sections.Gravity.MaterialCKFirstOrder ParameterCircle
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Quantum.CompactReference

def actualRingTiltPreparation (e : ℝ) (τ : ℝ×ℝ) (δ : ℝ) : PreparationParameters :=
  (δ,e,τ.1,τ.2)

def actualRingTiltCut (e : ℝ) (τ : ℝ×ℝ) (w : ℝ×ℝ) : TX JointTransverse :=
  fixedParameter (actualRingTiltPreparation e τ w.1) (0,angularCenter tOriginalOrder w.2)

def actualRingTiltReindex (e : ℝ) (τ : ℝ×ℝ) (q : TX JointTransverse) : TX JointTransverse :=
  (q.1,q.2.1,actualRingTiltPreparation e τ q.2.2.2.1)

theorem actual_ring_tilt_reindex_analytic (e : ℝ) (τ : ℝ×ℝ) (q : TX JointTransverse) :
    AnalyticAt ℝ (actualRingTiltReindex e τ) q := by
  exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).prod
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_const))))

theorem actual_ring_tilt_reindex_cut (e : ℝ) (τ : ℝ×ℝ) (w : ℝ×ℝ) :
    actualRingTiltReindex e τ (nativeRingParameterPoint w)=actualRingTiltCut e τ w := rfl

theorem actual_ring_tilt_fibre_from_same_history
    (X : TX JointTransverse→MovingInput) (e : ℝ) (τ : ℝ×ℝ) (δ : ℝ) :
    parameterFibre (X∘actualRingTiltReindex e τ) (0,δ,0,0) =
      parameterFibre X (actualRingTiltPreparation e τ δ) := rfl

def actualTiltedRingProbe (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Fin 9→Tangent) (e : ℝ) (τ : ℝ×ℝ)
    (w : ℝ×ℝ) (i j : Fin 4) (a : Fin 9) : ℝ :=
  let Y:=parameterFibre X (actualRingTiltPreparation e τ w.1)
  actualMaterialNormalTensor p.κ (movingLaboratory p∘Y) (movingU p∘Y) (movingInv p∘Y)
    (0,angularCenter tOriginalOrder w.2) physicalTemporalAxis (N w a) i j

def actualTiltedRingNine (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Fin 9→Tangent) (e : ℝ) (τ : ℝ×ℝ)
    (w : ℝ×ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  let Y:=parameterFibre X (actualRingTiltPreparation e τ w.1)
  actualMaterialNineNormalMatrix p.κ (movingLaboratory p∘Y) (movingU p∘Y) (movingInv p∘Y)
    (0,angularCenter tOriginalOrder w.2) physicalTemporalAxis (N w)

def actualTiltedRingTimeRow (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Fin 9→Tangent) (e : ℝ) (τ : ℝ×ℝ)
    (w : ℝ×ℝ) : Fin 9→ℝ := fun a=>actualTiltedRingProbe p X N e τ w 0 0 a

theorem original_actual_tilted_ring_probe_analytic
    (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Fin 9→Tangent) (e : ℝ) (τ : ℝ×ℝ)
    (y : ℝ) (i j : Fin 4) (a : Fin 9)
    (AX : AnalyticAt ℝ X (actualRingTiltCut e τ (0,y)))
    (PF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (X (actualRingTiltCut e τ (0,y))))
    (AN : AnalyticTangent (fun w=>N w a) (0,y)) :
    AnalyticAt ℝ (fun w=>actualTiltedRingProbe p X N e τ w i j a) (0,y) := by
  let r := actualRingTiltReindex e τ
  have AR : AnalyticAt ℝ r (nativeRingParameterPoint (0,y)) := actual_ring_tilt_reindex_analytic _ _ _
  have RX : AnalyticAt ℝ X (r (nativeRingParameterPoint (0,y))) := by
    rw [show r (nativeRingParameterPoint (0,y))=actualRingTiltCut e τ (0,y) from rfl]
    exact AX
  have RPF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      ((X∘r) (nativeRingParameterPoint (0,y))) := PF
  exact original_actual_frozen_ring_tensor_jointly_analytic p (X∘r) (fun w=>N w a) y i j
    (RX.comp AR) RPF AN

/-- The hypotheses called hc in the original compact_tilt are read
from the same named joint physical X and carried probe field N. -/
theorem original_actual_tilted_ring_raw_readouts_continuous
    (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Fin 9→Tangent) (e : ℝ) (τ : ℝ×ℝ)
    (y : ℝ) (AX : AnalyticAt ℝ X (actualRingTiltCut e τ (0,y)))
    (PF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (X (actualRingTiltCut e τ (0,y))))
    (AN : ∀ a, AnalyticTangent (fun w=>N w a) (0,y)) :
    ContinuousAt (actualTiltedRingNine p X N e τ) (0,y) ∧
      ContinuousAt (actualTiltedRingTimeRow p X N e τ) (0,y) := by
  constructor
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro a
    change ContinuousAt (fun w=>actualTiltedRingProbe p X N e τ w
      (materialNineMetricPair i).1 (materialNineMetricPair i).2 a) (0,y)
    exact (original_actual_tilted_ring_probe_analytic p X N e τ y _ _ a AX PF (AN a)).continuousAt
  · apply continuousAt_pi.mpr
    intro a
    exact (original_actual_tilted_ring_probe_analytic p X N e τ y 0 0 a AX PF (AN a)).continuousAt

theorem original_actual_tilted_ring_cofactor_is_lifted_raw_readouts
    (p : ChartParameters) (X : TX JointTransverse→MovingInput)
    (N : (ℝ×ℝ)→Fin 9→Tangent) (e : ℝ) (τ : ℝ×ℝ) (w : ℝ×ℝ) :
    let Y:=parameterFibre X (actualRingTiltPreparation e τ w.1)
    actualMaterialMissingArray p.κ (movingLaboratory p∘Y) (movingU p∘Y) (movingInv p∘Y)
      (0,angularCenter tOriginalOrder w.2) physicalTemporalAxis (N w) =
      materialNineSymmetricCoefficients (-(actualTiltedRingTimeRow p X N e τ w ᵥ*
        (actualTiltedRingNine p X N e τ w)⁻¹)) := rfl

#print axioms actual_ring_tilt_reindex_analytic
#print axioms actual_ring_tilt_reindex_cut
#print axioms actual_ring_tilt_fibre_from_same_history
#print axioms original_actual_tilted_ring_probe_analytic
#print axioms original_actual_tilted_ring_raw_readouts_continuous
#print axioms original_actual_tilted_ring_cofactor_is_lifted_raw_readouts
end SAQG.Sections.Gravity.MaterialExterior

