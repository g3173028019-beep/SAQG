import Gravity.Section09ActualCorrectionFixedKernel
import Gravity.Section09ActualCorrectionMarkAtomic

/-! Explicit fixed outer laws for the same-moving-input mark and decoder
coefficients. All rank domains are the actual target chart and mark
domains, independent of which perturbed immersion reads them. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingActualMark offsetDecodedMatrix

def commonNativeMarkDomain (B : Set (MovingInput×MovingInput)) : Set (CorrectionJet MovingInput 1) :=
  correctionNativeMarkSeed ⁻¹' B

def commonNativeMarkAxialDomain (p : ChartParameters) (B : Set (MovingInput×MovingInput)) :
    Set (CorrectionJet MovingInput 2) :=
  correctionJetValue ⁻¹' commonNativeMarkDomain B ∩ (correctionNativeAxialDenOuter p) ⁻¹' ({0}ᶜ : Set ℝ)

def commonNativeMarkCovector (p : ChartParameters) (B : Set (MovingInput×MovingInput))
    (hB : IsOpen B) (F : ContDiffOn ℝ ∞ (movingActualMark p) B)
    (isP : Bool) (v : MovingInput) : FixedCorrectionKernel MovingInput 1 := by
  let U := commonNativeMarkDomain B
  have O : IsOpen U := hB.preimage correction_native_mark_seed_smooth.continuous
  let f := fun a=>if isP then correctionNativeMarkPOuter p a v else correctionNativeMarkSOuter p a v
  refine ⟨f,U,O,?_⟩
  intro a ha
  have M : ContDiffAt ℝ ∞ (movingActualMark p) (correctionNativeMarkSeed a) :=
    (F _ ha).contDiffAt (hB.mem_nhds ha)
  have V := correction_native_mark_covectors_smooth p a M
  cases isP
  · exact (V.2.clm_apply contDiffAt_const).contDiffWithinAt
  · exact (V.1.clm_apply contDiffAt_const).contDiffWithinAt

def commonNativeMarkAxial (p : ChartParameters) (B : Set (MovingInput×MovingInput))
    (hB : IsOpen B) (F : ContDiffOn ℝ ∞ (movingActualMark p) B) (i : Fin 4) :
    FixedCorrectionKernel MovingInput 2 := by
  let U := correctionJetValue (E:=MovingInput) (r:=1) ⁻¹' commonNativeMarkDomain B
  have O : IsOpen U := (hB.preimage correction_native_mark_seed_smooth.continuous).preimage
    (correction_jet_value_smooth 1).continuous
  have M (a : CorrectionJet MovingInput 2) (ha : a∈U) :
      ContDiffAt ℝ ∞ (movingActualMark p) (correctionNativeMarkSeed (correctionJetValue a)) :=
    (F _ ha).contDiffAt (hB.mem_nhds ha)
  have C : ContinuousOn (correctionNativeAxialDenOuter p) U := fun a ha=>
    (original_native_axial_det_outer_smooth p a (M a ha)).continuousAt.continuousWithinAt
  exact ⟨correctionNativeAxialFactorOuter p i,commonNativeMarkAxialDomain p B,
    C.isOpen_inter_preimage O isClosed_singleton.isOpen_compl,
    fun a ha=>(original_native_axial_factor_outer_smooth p i a (M a ha.1) ha.2).contDiffWithinAt⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
theorem original_common_native_mark_covector_readback
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    {O : Set H} {B : Set (MovingInput×MovingInput)} (hB : IsOpen B)
    (F : ContDiffOn ℝ ∞ (movingActualMark p) B)
    (into : MapsTo (actualMovingMarkJet X (d 3)) O B) (b : Bool) (v : MovingInput) :
    (commonNativeMarkCovector p B hB F b v).Registers d X O
      (fun q=>if b then actualMovingMarkP p X (d 3) q v else actualMovingMarkS p X (d 3) q v) := by
  refine ⟨?_,?_⟩
  · intro q hq
    change correctionNativeMarkSeed (actualCorrectionDirectionalJet d 1 X q)∈B
    rw [correction_native_mark_seed_exact]
    exact into hq
  · intro q _
    cases b
    · simp only [Bool.false_eq_true,ite_false,commonNativeMarkCovector,actualMovingMarkS,
        correctionNativeMarkSOuter,Function.comp_apply,correction_native_mark_seed_exact]
    · simp only [ite_true,commonNativeMarkCovector,actualMovingMarkP,
        correctionNativeMarkPOuter,Function.comp_apply,correction_native_mark_seed_exact]

theorem original_common_native_mark_axial_readback
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    {O : Set H} {B : Set (MovingInput×MovingInput)} (hO : IsOpen O) (hB : IsOpen B)
    (sX : ContDiffOn ℝ ∞ X O) (F : ContDiffOn ℝ ∞ (movingActualMark p) B)
    (into : MapsTo (actualMovingMarkJet X (d 3)) O B)
    (rank : ∀ q∈O,actualMovingMarkAxialDet p X d q≠0) (i : Fin 4) :
    (commonNativeMarkAxial p B hB F i).Registers d X O (fun q=>actualMovingMarkAxialFactor p X d q i) := by
  have M (q : H) (hq : q∈O) : ContDiffAt ℝ ∞ (movingActualMark p) (actualMovingMarkJet X (d 3) q) :=
    (F _ (into hq)).contDiffAt (hB.mem_nhds (into hq))
  refine ⟨?_,?_⟩
  · intro q hq
    refine ⟨?_,?_⟩
    · change correctionNativeMarkSeed (correctionJetValue (actualCorrectionDirectionalJet d 2 X q))∈B
      rw [original_actual_directional_jet_value,correction_native_mark_seed_exact]
      exact into hq
    · change correctionNativeAxialDenOuter p (actualCorrectionDirectionalJet d 2 X q)≠0
      rw [(original_native_axial_factor_outer_exact p X d hO sX hq (M q hq) i).1]
      exact rank q hq
  · intro q hq
    exact (original_native_axial_factor_outer_exact p X d hO sX hq (M q hq) i).2.symm

#print axioms original_common_native_mark_covector_readback
#print axioms original_common_native_mark_axial_readback
end SAQG.Sections.Gravity.MaterialGramConnection
