import Gravity.Section09ActualCorrectionProfileCurl
import Gravity.Section09ActualCorrectionProfileRegularity

/-! The literal physical curl ratio is an actual fourth directional-jet
coefficient, smooth on one real open regular profile tube. Then at a
fixed mask support the Fourier layer can compactly extend it. -/
noncomputable section
open Set Matrix Filter
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 1000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv
  correctionProfileDensityOuter correctionProfileCurlOuter

abbrev ProfileJet3 := CorrectionJet CorrectionProfileBase 3
abbrev ProfileJet4 := CorrectionJet CorrectionProfileBase 4

def profileOpenOmega (p : ChartParameters) (O : Set MovingInput) : Set ProfileJet3 :=
  correctionJetValue ⁻¹' profileOpenC p O

def profileOpenCurl (p : ChartParameters) (O : Set MovingInput) : Set ProfileJet4 :=
  correctionJetValue ⁻¹' profileOpenOmega p O

def profileOpenRatio (p : ChartParameters) (O : Set MovingInput) : Set ProfileJet4 :=
  profileOpenCurl p O ∩ (correctionProfileCurlDenOuter p) ⁻¹' ({0}ᶜ : Set ℝ)

theorem original_profile_Omega_regular_smooth
    (p : ChartParameters) (O : Set MovingInput)
    (F : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (a : ProfileJet3) (ha : a∈profileOpenOmega p O) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun z=>correctionProfileDensityOuter p z k) a := by
  have E : correctionJetValue a ∈ profileOpenC p O := ha
  exact original_correction_profile_density_outer_smooth p a (F _ E.1.1.1)
    E.1.1.2 E.1.2 E.2 k

theorem original_profile_curl_ratio_regular_open_and_smooth
    (p : ChartParameters) (O : Set MovingInput) (hO : IsOpen O)
    (F : ∀ q∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (j : Fin 3) :
    IsOpen (profileOpenRatio p O) ∧
      ContDiffOn ℝ ∞ (fun a=>correctionProfileCurlRatioOuter p a j) (profileOpenRatio p O) := by
  have OC := (original_profile_actual_regular_domains_open p O hO F).2.2
  have O₃ : IsOpen (profileOpenOmega p O) :=
    OC.preimage (correction_jet_value_smooth (E:=CorrectionProfileBase) 2).continuous
  have O₄ : IsOpen (profileOpenCurl p O) :=
    O₃.preimage (correction_jet_value_smooth (E:=CorrectionProfileBase) 3).continuous
  have den : ContinuousOn (correctionProfileCurlDenOuter p) (profileOpenCurl p O) := by
    intro a ha
    have V := (correction_jet_value_smooth (E:=CorrectionProfileBase) 3).contDiffAt (x:=a)
    have Ω (k : Fin 4) : ContDiffAt ℝ ∞ (fun z=>correctionProfileDensityOuter p z k) (correctionJetValue a) :=
      original_profile_Omega_regular_smooth p O F (correctionJetValue a) ha k
    have K (i k : Fin 4) : ContDiffAt ℝ ∞
        (correctionDifferentiateOuter (fun z=>correctionProfileDensityOuter p z i) k) a :=
      (((Ω i).fderiv_right (by simp)).comp a V).clm_apply
        (correction_jet_derivative_smooth (E:=CorrectionProfileBase) 3 k).contDiffAt
    have f (j : Fin 3) : ContDiffAt ℝ ∞ (fun x=>correctionProfileCurlOuter p x j) a := by
      unfold correctionProfileCurlOuter
      exact (K j.succ 0).sub (K 0 j.succ)
    have S : ContDiffAt ℝ ∞ (correctionProfileCurlDenOuter p) a :=
      ContDiffAt.sum (s:=Finset.univ) (fun k _=>(f k).pow 2)
    exact S.continuousAt.continuousWithinAt
  refine ⟨den.isOpen_inter_preimage O₄ isClosed_singleton.isOpen_compl,?_⟩
  intro a ha
  exact (original_correction_profile_curl_ratio_smooth p a
    (original_profile_Omega_regular_smooth p O F (correctionJetValue a) ha.1) ha.2 j).contDiffWithinAt

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_profile_curl_ratio_register_actual
    (p : ChartParameters) (Y : H→CorrectionProfileBase) (d : Fin 4→H)
    {O : Set H} {D : Set MovingInput} (hO : IsOpen O) (hD : IsOpen D)
    (sY : ContDiffOn ℝ ∞ Y O)
    (F : ∀ q∈D,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (into : MapsTo (actualCorrectionDirectionalJet d 2 Y) O (profileOpenC p D))
    (Ω : H→Fin 4→ℝ)
    (literal : ∀ k,EqOn (fun x=>Ω x k)
      ((fun z=>correctionProfileDensityOuter p z k) ∘ actualCorrectionDirectionalJet d 3 Y) O)
    (nonzero : ∀ q∈O,materialCurlSquare (d 0) (fun j=>d j.succ)
      (fun x=>Ω x 0) (fun j x=>Ω x j.succ) q≠0) (j : Fin 3) :
    Nonempty (CorrectionCoefficientAtOrder d Y
      (fun x=> materialActualCurl (d 0) (d j.succ) (fun y=>Ω y 0) (fun y=>Ω y j.succ) x /
        materialCurlSquare (d 0) (fun j=>d j.succ) (fun y=>Ω y 0) (fun j y=>Ω y j.succ) x)
      O 4) := by
  have A := original_profile_curl_ratio_regular_open_and_smooth p D hD F j
  have J₃ : MapsTo (actualCorrectionDirectionalJet d 3 Y) O (profileOpenOmega p D) := by
    intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d 3 Y q)∈profileOpenC p D
    rw [original_actual_directional_jet_value]
    exact into hq
  have J₄ : MapsTo (actualCorrectionDirectionalJet d 4 Y) O (profileOpenCurl p D) := by
    intro q hq
    change correctionJetValue (actualCorrectionDirectionalJet d 4 Y q)∈profileOpenOmega p D
    rw [original_actual_directional_jet_value]
    exact J₃ hq
  have S (q : H) (hq : q∈O) (k : Fin 4) : DifferentiableAt ℝ (fun z=>correctionProfileDensityOuter p z k)
      (actualCorrectionDirectionalJet d 3 Y q) := (original_profile_Omega_regular_smooth p D F _ (J₃ hq) k).differentiableAt (by simp)
  have ExactDen (q : H) (hq : q∈O) :=
    original_correction_profile_denominator_from_literal_density p Y d hO sY hq Ω literal (S q hq)
  have ExactCurl (q : H) (hq : q∈O) :=
    original_correction_profile_curl_from_literal_density p Y d hO sY hq j Ω literal (S q hq)
  refine ⟨⟨(fun a=>correctionProfileCurlRatioOuter p a j),profileOpenRatio p D,A.1,A.2,?_,?_⟩⟩
  · intro q hq
    refine ⟨J₄ hq,?_⟩
    change correctionProfileCurlDenOuter p (actualCorrectionDirectionalJet d 4 Y q)≠0
    rw [ExactDen q hq]
    exact nonzero q hq
  · intro q hq
    exact (congrArg₂ (·/·) (ExactCurl q hq) (ExactDen q hq)).symm

#print axioms original_profile_Omega_regular_smooth
#print axioms original_profile_curl_ratio_regular_open_and_smooth
#print axioms original_profile_curl_ratio_register_actual
end SAQG.Sections.Gravity.MaterialGramConnection
