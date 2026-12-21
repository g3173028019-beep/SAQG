import Gravity.Section09ActualCorrectionProfileDensity
import Gravity.Section09ActualCorrectionCoefficientClosure

/-! Genuine open domains for the physical profile coefficients. Rank
gates refer to the reconstructed matrices in one common raw state jet;
they are not independent fitted scalar margin profiles. -/
noncomputable section
open Set Matrix Filter
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv
  nativeCorrectionGammaOuter nativeCorrectionTangentGram nativeCorrectionNormalProjection
  nativeCorrectionNineNormalOuter nativeCorrectionSlotsOuter correctionProfileCOuter

abbrev ProfileJet2 := CorrectionJet CorrectionProfileBase 2

def profileTargetBase (a : ProfileJet2) : MovingInput :=
  correctionNativeBase (correctionJetValue (correctionProfileXJet a))

def profileOuterGram (p : ChartParameters) (a : ProfileJet2) : MaterialSmallMatrix :=
  nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p (correctionProfileXJet a)).1

def profileOuterNine (p : ChartParameters) (a : ProfileJet2) : Matrix (Fin 9) (Fin 9) ℝ :=
  nativeCorrectionNineNormalOuter p.κ (correctionProfileReadout a)
    (nativeCorrectionSlotsOuter p (correctionProfileXJet a))

def profileOpenG (p : ChartParameters) (O : Set MovingInput) : Set ProfileJet2 :=
  profileTargetBase ⁻¹' O ∩ (fun a=>(profileOuterGram p a).det) ⁻¹' ({0}ᶜ : Set ℝ)

def profileOpenM (p : ChartParameters) (O : Set MovingInput) : Set ProfileJet2 :=
  profileOpenG p O ∩ (fun a=>(profileOuterNine p a).det) ⁻¹' ({0}ᶜ : Set ℝ)

def profileOpenC (p : ChartParameters) (O : Set MovingInput) : Set ProfileJet2 :=
  profileOpenM p O ∩ (fun a=>(correctionProfileCOuter p a).det) ⁻¹' ({0}ᶜ : Set ℝ)

private theorem profile_target_base_smooth : ContDiff ℝ ∞ profileTargetBase := by
  have V : ContDiff ℝ ∞ (correctionNativeBase (r:=1)) :=
    contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) (fun _=>0)
  exact V.comp ((correction_jet_value_smooth 1).comp (correction_profile_x_jet_smooth 2))

private theorem profile_slot_smooth (p : ChartParameters) (a : ProfileJet2)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (profileTargetBase a)) :
    ContDiffAt ℝ ∞ (nativeCorrectionSlotsOuter p ∘ correctionProfileXJet) a :=
  (nativeCorrectionSlotsOuter_smooth p (correctionProfileXJet a) F).comp a
    (correction_profile_x_jet_smooth 2).contDiffAt

theorem profile_true_gram_smooth (p : ChartParameters) (a : ProfileJet2)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (profileTargetBase a)) :
    MaterialSmoothRows (profileOuterGram p) a := by
  have V := profile_slot_smooth p a F
  intro i j
  unfold profileOuterGram nativeCorrectionTangentGram
  exact nativeCorrectionTargetPairContDiffAt p.κ (contDiffAt_pi.mp V.fst j) (contDiffAt_pi.mp V.fst i)

theorem profile_true_nine_smooth (p : ChartParameters) (a : ProfileJet2)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (profileTargetBase a))
    (g : (profileOuterGram p a).det≠0) :
    MaterialSmoothRows (profileOuterNine p) a := by
  let S : ProfileJet2→NativeCofactorSlots := nativeCorrectionSlotsOuter p ∘ correctionProfileXJet
  have A := profile_slot_smooth p a F
  have R := (correction_profile_readout_smooth 2).contDiffAt (x:=a)
  have V (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>(S x).1 i) a := contDiffAt_pi.mp A.fst i
  have N (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>nativeCorrectionNormalProjection p.κ
      (S x).1 (correctionProfileReadout x j)) a :=
    original_correction_projected_reference_profile_smooth p.κ V (contDiffAt_pi.mp R j) g
  have B (i j : Fin 4) : ContDiffAt ℝ ∞ (fun x=>(S x).2 i j) a :=
    contDiffAt_pi.mp (contDiffAt_pi.mp A.snd i) j
  intro i j
  unfold profileOuterNine nativeCorrectionNineNormalOuter
  exact contDiffAt_const.mul (nativeCorrectionTargetPairContDiffAt p.κ (N j)
    (B (materialNineMetricPair i).1 (materialNineMetricPair i).2))

theorem original_profile_actual_regular_domains_open
    (p : ChartParameters) (O : Set MovingInput) (hO : IsOpen O)
    (S : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    IsOpen (profileOpenG p O) ∧ IsOpen (profileOpenM p O) ∧ IsOpen (profileOpenC p O) := by
  have O₀ : IsOpen (profileTargetBase ⁻¹' O) := hO.preimage profile_target_base_smooth.continuous
  have G : ContinuousOn (fun a=>(profileOuterGram p a).det) (profileTargetBase ⁻¹' O) := fun a ha=>
    (profile_true_gram_smooth p a (S _ ha)).det.continuousAt.continuousWithinAt
  have O₁ : IsOpen (profileOpenG p O) := G.isOpen_inter_preimage O₀ isClosed_singleton.isOpen_compl
  have M : ContinuousOn (fun a=>(profileOuterNine p a).det) (profileOpenG p O) := fun a ha=>
    (profile_true_nine_smooth p a (S _ ha.1) ha.2).det.continuousAt.continuousWithinAt
  have O₂ : IsOpen (profileOpenM p O) := M.isOpen_inter_preimage O₁ isClosed_singleton.isOpen_compl
  have C : ContinuousOn (fun a=>(correctionProfileCOuter p a).det) (profileOpenM p O) := fun a ha=>
    (original_correction_profile_c_outer_smooth p a (S _ ha.1.1) ha.1.2 ha.2).det.continuousAt.continuousWithinAt
  exact ⟨O₁,O₂,C.isOpen_inter_preimage O₂ isClosed_singleton.isOpen_compl⟩

theorem original_profile_metric_coefficients_smooth_on_regular
    (p : ChartParameters) (O : Set MovingInput)
    (S : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (i j : Fin 4) (a b : Fin 9) (k : Fin 4) :
    ContDiffOn ℝ ∞ (fun u=>(profileOuterGram p u)⁻¹ i j) (profileOpenG p O) ∧
    ContDiffOn ℝ ∞ (fun u=>(profileOuterNine p u)⁻¹ a b) (profileOpenM p O) ∧
    ContDiffOn ℝ ∞ (fun u=>correctionProfileCOuter p u i j) (profileOpenM p O) ∧
    ContDiffOn ℝ ∞ (fun u=>(correctionProfileCOuter p u)⁻¹ i j) (profileOpenC p O) ∧
    ContDiffOn ℝ ∞ (fun u=>correctionProfileGammaOuter p u k i j) (profileOpenG p O) := by
  refine ⟨fun u hu=>((profile_true_gram_smooth p u (S _ hu.1)).inv hu.2 i j).contDiffWithinAt,
    fun u hu=>((profile_true_nine_smooth p u (S _ hu.1.1) hu.1.2).inv hu.2 a b).contDiffWithinAt,
    fun u hu=>(original_correction_profile_c_outer_smooth p u (S _ hu.1.1) hu.1.2 hu.2 i j).contDiffWithinAt,
    fun u hu=>((original_correction_profile_c_outer_smooth p u (S _ hu.1.1.1) hu.1.1.2 hu.1.2).inv hu.2 i j).contDiffWithinAt,
    ?_⟩
  intro u hu
  let G := fun z : CorrectionJet MovingInput 2=>nativeCorrectionGammaOuter p z k i j
  have Q : ContDiffAt ℝ ∞ G (correctionProfileXJet u) :=
    original_native_correction_gamma_outer_smooth p _ (S _ hu.1) hu.2 k i j
  exact (Q.comp u (correction_profile_x_jet_smooth 2).contDiffAt).contDiffWithinAt

#print axioms profile_true_gram_smooth
#print axioms profile_true_nine_smooth
#print axioms original_profile_actual_regular_domains_open
#print axioms original_profile_metric_coefficients_smooth_on_regular
end SAQG.Sections.Gravity.MaterialGramConnection
