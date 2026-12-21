import Gravity.Section09ActualCorrectionMovingMarkOuter
import Gravity.Section09ActualCorrectionCoefficientClosure

/-! The actual regular moving P,S and P/Q axial cofactor are not free
coefficients in the Fourier stage: explicitly register their first and
second physical jets on the genuine open native mark domain. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingActualMark
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_native_axial_det_outer_smooth
    (p : ChartParameters) (a : CorrectionJet MovingInput 2)
    (hM : ContDiffAt ℝ ∞ (movingActualMark p) (correctionNativeMarkSeed (correctionJetValue a))) :
    ContDiffAt ℝ ∞ (correctionNativeAxialDenOuter p) a := by
  let J := correctionJetValue (r:=1) (E:=MovingInput)
  let V := correctionNativeJetVelocity
  have TJ := (correction_jet_value_smooth (E:=MovingInput) 1).contDiffAt (x:=a)
  obtain ⟨P,S⟩ := correction_native_mark_covectors_smooth p (J a) hM
  have P' := P.comp a TJ
  have Q' : ContDiffAt ℝ ∞ (correctionNativeMarkQOuter p) a :=
    (S.comp a TJ).sub (((P.fderiv_right (by simp)).comp a TJ).clm_apply
      (correction_jet_derivative_smooth (E:=MovingInput) 1 3).contDiffAt)
  have X (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>V (J x) i) a :=
    ((contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) (Fin.cons i.succ Fin.elim0)).contDiffAt).comp a TJ
  have Pj (i : Fin 4) := P'.clm_apply (X i)
  have Qj (i : Fin 4) := Q'.clm_apply (X i)
  exact ((Pj 0).mul (Qj 2)).sub ((Pj 2).mul (Qj 0))

theorem original_actual_native_mark_atomic_coefficients
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    {O : Set H} {D : Set (MovingInput×MovingInput)}
    (hO : IsOpen O) (hD : IsOpen D) (sX : ContDiffOn ℝ ∞ X O)
    (mS : ContDiffOn ℝ ∞ (movingActualMark p) D)
    (into : MapsTo (actualMovingMarkJet X (d 3)) O D)
    (rank : ∀ q∈O,actualMovingMarkAxialDet p X d q≠0)
    (W : MovingInput) (i : Fin 4) :
    Nonempty (CorrectionCoefficientAtOrder d X (fun q=>actualMovingMarkP p X (d 3) q W) O 1) ∧
    Nonempty (CorrectionCoefficientAtOrder d X (fun q=>actualMovingMarkS p X (d 3) q W) O 1) ∧
    Nonempty (CorrectionCoefficientAtOrder d X (fun q=>actualMovingMarkAxialFactor p X d q i) O 2) := by
  let U₁ := correctionNativeMarkSeed ⁻¹' D
  let U₂ := correctionJetValue ⁻¹' U₁
  have O₁ : IsOpen U₁ := hD.preimage correction_native_mark_seed_smooth.continuous
  have O₂ : IsOpen U₂ := O₁.preimage (correction_jet_value_smooth (E:=MovingInput) 1).continuous
  have S₁ (a : CorrectionJet MovingInput 1) (ha : a∈U₁) :
      ContDiffAt ℝ ∞ (movingActualMark p) (correctionNativeMarkSeed a) :=
    (mS _ ha).contDiffAt (hD.mem_nhds ha)
  have J₁ : MapsTo (actualCorrectionDirectionalJet d 1 X) O U₁ := by
    intro q hq
    change correctionNativeMarkSeed (actualCorrectionDirectionalJet d 1 X q)∈D
    rw [correction_native_mark_seed_exact]
    exact into hq
  have J₂ : MapsTo (actualCorrectionDirectionalJet d 2 X) O U₂ := by
    intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d 2 X q)∈U₁
    rw [original_actual_directional_jet_value]
    exact J₁ hq
  let Δ := correctionNativeAxialDenOuter p
  let Uₐ := U₂∩Δ ⁻¹' ({0}ᶜ : Set ℝ)
  have UΔ : ContinuousOn Δ U₂ := fun a ha=>
    (original_native_axial_det_outer_smooth p a (S₁ _ ha)).continuousAt.continuousWithinAt
  have Oₐ : IsOpen Uₐ := UΔ.isOpen_inter_preimage O₂ isClosed_singleton.isOpen_compl
  have Jₐ : MapsTo (actualCorrectionDirectionalJet d 2 X) O Uₐ := by
    intro q hq
    have M := (mS _ (into hq)).contDiffAt (hD.mem_nhds (into hq))
    refine ⟨J₂ hq,?_⟩
    change Δ (actualCorrectionDirectionalJet d 2 X q)≠0
    unfold Δ
    rw [(original_native_axial_factor_outer_exact p X d hO sX hq M i).1]
    exact rank q hq
  refine ⟨⟨⟨fun a=>correctionNativeMarkPOuter p a W,U₁,O₁,?_,J₁,?_⟩⟩,
    ⟨⟨fun a=>correctionNativeMarkSOuter p a W,U₁,O₁,?_,J₁,?_⟩⟩,
    ⟨⟨correctionNativeAxialFactorOuter p i,Uₐ,Oₐ,?_,Jₐ,?_⟩⟩⟩
  · exact fun a ha=>(((correction_native_mark_covectors_smooth p a (S₁ a ha)).1).clm_apply
      contDiffAt_const).contDiffWithinAt
  · intro q _
    simp only [actualMovingMarkP,correctionNativeMarkPOuter,Function.comp_apply,correction_native_mark_seed_exact]
  · exact fun a ha=>(((correction_native_mark_covectors_smooth p a (S₁ a ha)).2).clm_apply
      contDiffAt_const).contDiffWithinAt
  · intro q _
    simp only [actualMovingMarkS,correctionNativeMarkSOuter,Function.comp_apply,correction_native_mark_seed_exact]
  · exact fun a ha=>(original_native_axial_factor_outer_smooth p i a (S₁ _ ha.1) ha.2).contDiffWithinAt
  · intro q hq
    have M := (mS _ (into hq)).contDiffAt (hD.mem_nhds (into hq))
    exact (original_native_axial_factor_outer_exact p X d hO sX hq M i).2.symm

#print axioms original_native_axial_det_outer_smooth
#print axioms original_actual_native_mark_atomic_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
