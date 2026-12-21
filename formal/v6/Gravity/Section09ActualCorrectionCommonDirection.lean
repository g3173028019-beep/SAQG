import Gravity.Section09ActualCorrectionCommonProfileCore

/-! Native tangent and the carried reference normals in every metric
coordinate read the one current profile. The reference frame is not
refit at each point, and is not replaced by constant normal columns. -/
noncomputable section
open Set Matrix
open scoped ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv
  nativeCorrectionSlotsOuter profileOuterGram actualMaterialGramArray

def nativeProfileVelocity (p : ChartParameters) (a : ProfileJet2) (i : Fin 4) : Tangent :=
  (nativeCorrectionSlotsOuter p (correctionProfileXJet a)).1 i

def nativeProfileProjected (p : ChartParameters) (a : ProfileJet2) (j : Fin 9) : Tangent :=
  nativeCorrectionNormalProjection p.κ (nativeProfileVelocity p a) (correctionProfileReadout a j)

theorem native_profile_velocity_smooth (p : ChartParameters) (D : Set MovingInput)
    (F : SmoothPhysicalProfileChart p D) {a : ProfileJet2} (ha : a∈profileOpenG p D) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun z=>nativeProfileVelocity p z i) a := by
  have S : ContDiffAt ℝ ∞ (nativeCorrectionSlotsOuter p ∘ correctionProfileXJet) a :=
    (nativeCorrectionSlotsOuter_smooth p (correctionProfileXJet a) (F _ ha.1)).comp a
      (correction_profile_x_jet_smooth 2).contDiffAt
  exact contDiffAt_pi.mp S.fst i

theorem native_profile_projected_smooth (p : ChartParameters) (D : Set MovingInput)
    (F : SmoothPhysicalProfileChart p D) {a : ProfileJet2} (ha : a∈profileOpenG p D) (j : Fin 9) :
    ContDiffAt ℝ ∞ (fun z=>nativeProfileProjected p z j) a := by
  have G : (nativeCorrectionTangentGram p.κ (nativeProfileVelocity p a)).det≠0 := by
    have Q : (profileOuterGram p a).det≠0 := ha.2
    unfold profileOuterGram at Q
    change (nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p (correctionProfileXJet a)).1).det≠0
    exact Q
  exact original_correction_projected_reference_profile_smooth p.κ
    (native_profile_velocity_smooth p D F ha)
    (contDiffAt_pi.mp (correction_profile_readout_smooth 2).contDiffAt j) G

def commonNativeProfileDirection (p : ChartParameters) (D : Set MovingInput) (hD : IsOpen D)
    (F : SmoothPhysicalProfileChart p D) (ell : Tangent→L[ℝ]ℝ) (i : Fin 4 ⊕ Fin 9) :
    FixedProfileKernel 2 :=
  ⟨fun a=>ell (i.elim (nativeProfileVelocity p a) (nativeProfileProjected p a)),
    profileOpenG p D,(original_profile_actual_regular_domains_open p D hD F).1,
    fun a ha=>by
      cases i with
      | inl j => exact (ell.contDiff.contDiffAt.comp a (native_profile_velocity_smooth p D F ha j)).contDiffWithinAt
      | inr j => exact (ell.contDiff.contDiffAt.comp a (native_profile_projected_smooth p D F ha j)).contDiffWithinAt⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem ActualMovingProfileRegion.commonDirection
    {p : ChartParameters} {X : H→MovingInput} {R : H→CorrectionBackgroundProfile} {d : Fin 4→H}
    {O : Set H} {D : Set MovingInput} (A : ActualMovingProfileRegion p X R d O D)
    (hD : IsOpen D) (F : SmoothPhysicalProfileChart p D) (ell : Tangent→L[ℝ]ℝ) (i : Fin 4 ⊕ Fin 9) :
    (commonNativeProfileDirection p D hD F ell i).Registers d (fun q=>(X q,R q)) O
      (fun q=>ell (i.elim (fun j=>targetVelocity (movingProfileLab p X) (movingProfileU p X)
        (movingProfileInv p X) (d j) q) (nativeCorrectionProjectedProfile p X d R q))) := by
  refine ⟨fun _ hq=>(A.commonCore F hq).1.1,?_⟩
  intro q hq
  let J := actualCorrectionDirectionalJet d 2 (fun q=>(X q,R q)) q
  let V := fun i=>targetVelocity (movingProfileLab p X) (movingProfileU p X)
    (movingProfileInv p X) (d i) q
  have Vq : nativeProfileVelocity p J=V := by
    unfold nativeProfileVelocity
    have XJ : correctionProfileXJet J=actualCorrectionDirectionalJet d 2 X q :=
      (original_actual_background_profile_is_same_jet d X R 2 A.open_source A.X_smooth A.R_smooth hq).1
    simp only [XJ]
    exact congrArg Prod.fst (original_native_correction_slots_outer_exact p X d A.open_source A.X_smooth
      (fun x hx=>F (X x) (A.image_inside hx)) hq)
  have Nq (j : Fin 9) : nativeProfileProjected p J j=nativeCorrectionProjectedProfile p X d R q j := by
    unfold nativeProfileProjected
    rw [Vq,show correctionProfileReadout J=R q from rfl]
    rfl
  cases i with
  | inl i => exact congrArg ell (congrFun Vq i).symm
  | inr i => exact congrArg ell (Nq i).symm

#print axioms ActualMovingProfileRegion.commonDirection
end SAQG.Sections.Gravity.MaterialGramConnection
