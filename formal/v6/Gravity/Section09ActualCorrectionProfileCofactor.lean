import Gravity.Section09ActualCorrectionDirectionalJetPair
import Gravity.Section09ActualCorrectionDensityOuter
import Gravity.Section09ActualCorrectionLocalJoin

/-! The same fixed carried normal profile as in the incoming local proof
is permitted to vary over the ring. It is now a background slot, not
a new high-grade unknown. Its true spatial derivatives enter C. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv

abbrev CorrectionBackgroundProfile := Fin 9→Tangent
abbrev CorrectionProfileBase := MovingInput×CorrectionBackgroundProfile

def correctionProfileXJet {r : ℕ} (a : CorrectionJet CorrectionProfileBase r) :
    CorrectionJet MovingInput r :=
  correctionJetMap (ContinuousLinearMap.fst ℝ MovingInput CorrectionBackgroundProfile) a

def correctionProfileReadout {r : ℕ} (a : CorrectionJet CorrectionProfileBase r) :
    CorrectionBackgroundProfile := (a (fun _=>0)).2

theorem correction_profile_x_jet_smooth (r : ℕ) :
    ContDiff ℝ ∞ (correctionProfileXJet (r:=r)) :=
  correctionJetMap_smooth r (ContinuousLinearMap.fst ℝ MovingInput CorrectionBackgroundProfile)

theorem correction_profile_readout_smooth (r : ℕ) :
    ContDiff ℝ ∞ (correctionProfileReadout (r:=r)) :=
  (contDiff_apply ℝ (fun _ : Fin r→Fin 5=>CorrectionProfileBase) _).snd

def correctionProfileCOuter (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 2) :
    MaterialSmallMatrix :=
  nativeCorrectionMissingOuter p.κ (correctionProfileReadout a)
    (nativeCorrectionSlotsOuter p (correctionProfileXJet a))

theorem original_correction_projected_reference_profile_smooth
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (κ : ℝ) {V : Z→Fin 4→Tangent} {R : Z→Tangent} {z : Z}
    (hV : ∀ i,ContDiffAt ℝ ∞ (fun x=>V x i) z) (hR : ContDiffAt ℝ ∞ R z)
    (hG : (nativeCorrectionTangentGram κ (V z)).det≠0) :
    ContDiffAt ℝ ∞ (fun x=>nativeCorrectionNormalProjection κ (V x) (R x)) z := by
  let G := fun x=>nativeCorrectionTangentGram κ (V x)
  let b := fun x i=>targetPair κ (R x) (V x i)
  have A : MaterialSmoothRows G z := fun i j=>nativeCorrectionTargetPairContDiffAt κ (hV j) (hV i)
  have hB (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>b x i) z :=
    nativeCorrectionTargetPairContDiffAt κ hR (hV i)
  have T (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>((G x)⁻¹ *ᵥ b x) i • V x i) z :=
    ((A.inv hG).mulVec hB i).smul (hV i)
  exact hR.sub (ContDiffAt.sum (s:=Finset.univ) (fun i _=>T i))

theorem original_correction_profile_C_smooth
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (κ : ℝ) {A : Z→NativeCofactorSlots} {R : Z→CorrectionBackgroundProfile} {z : Z}
    (hA : ContDiffAt ℝ ∞ A z) (hR : ContDiffAt ℝ ∞ R z)
    (g : (nativeCorrectionTangentGram κ (A z).1).det≠0)
    (m : (nativeCorrectionNineNormalOuter κ (R z) (A z)).det≠0) :
    MaterialSmoothRows (fun x=>nativeCorrectionMissingOuter κ (R x) (A x)) z := by
  have N (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>nativeCorrectionNormalProjection κ (A x).1 (R x j)) z :=
    original_correction_projected_reference_profile_smooth κ (contDiffAt_pi.mp hA.fst)
      (contDiffAt_pi.mp hR j) g
  have B (i j : Fin 4) : ContDiffAt ℝ ∞ (fun x=>(A x).2 i j) z :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hA.snd i) j
  let M := fun x=>nativeCorrectionNineNormalOuter κ (R x) (A x)
  have Ms : MaterialSmoothRows M z := by
    intro i j
    change ContDiffAt ℝ ∞ (fun x=>-2*targetPair κ
      (nativeCorrectionNormalProjection κ (A x).1 (R x j))
      ((A x).2 (materialNineMetricPair i).1 (materialNineMetricPair i).2)) z
    exact contDiffAt_const.mul (nativeCorrectionTargetPairContDiffAt κ
      (N j) (B (materialNineMetricPair i).1 (materialNineMetricPair i).2))
  let b := fun x j=>-2*targetPair κ (nativeCorrectionNormalProjection κ (A x).1 (R x j)) ((A x).2 0 0)
  have bs (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>b x j) z :=
    contDiffAt_const.mul (nativeCorrectionTargetPairContDiffAt κ (N j) (B 0 0))
  let w := fun x=>-(b x ᵥ* (M x)⁻¹)
  have ws (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w x j) z := by
    change ContDiffAt ℝ ∞ (fun x=>-(∑ i,b x i*((M x)⁻¹) i j)) z
    exact (ContDiffAt.sum (s:=Finset.univ) (fun i _=>(bs i).mul ((Ms.inv m) i j))).neg
  exact materialNineSymmetricCoefficients_smooth w z ws

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_correction_profile_C_exact
    (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) (sR : ContDiffOn ℝ ∞ R O)
    (F : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X q))
    {q : H} (hq : q∈O) :
    correctionProfileCOuter p (actualCorrectionDirectionalJet d 2 (fun x=>(X x,R x)) q) =
      actualMaterialMissingArray p.κ (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) q
        d (nativeCorrectionProjectedProfile p X d R q) := by
  let J := actualCorrectionDirectionalJet d 2 (fun x=>(X x,R x)) q
  have XJ : correctionProfileXJet J=actualCorrectionDirectionalJet d 2 X q :=
    (original_actual_background_profile_is_same_jet d X R 2 hO sX sR hq).1
  have RJ : correctionProfileReadout J=R q := rfl
  unfold correctionProfileCOuter
  rw [show correctionProfileReadout (actualCorrectionDirectionalJet d 2 (fun x=>(X x,R x)) q)=R q from RJ,
      show correctionProfileXJet (actualCorrectionDirectionalJet d 2 (fun x=>(X x,R x)) q)=
        actualCorrectionDirectionalJet d 2 X q from XJ,
      original_native_correction_slots_outer_exact p X d hO sX F hq]
  rfl

#print axioms correction_profile_x_jet_smooth
#print axioms original_correction_projected_reference_profile_smooth
#print axioms original_correction_profile_C_smooth
#print axioms original_actual_correction_profile_C_exact
end SAQG.Sections.Gravity.MaterialGramConnection
