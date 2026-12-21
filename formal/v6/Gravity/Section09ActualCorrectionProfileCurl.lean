import Gravity.Section09ActualCorrectionProfileDensity

/-! True density curl and its denominator in the registered varying
normal profile. The fourth derivative slots of the one base jet
produce the exact physical F_{0j}, including spatial profile terms. -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv

def correctionProfileCurlOuter (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 4)
    (j : Fin 3) : ℝ :=
  correctionDifferentiateOuter (fun z=>correctionProfileDensityOuter p z j.succ) 0 a -
    correctionDifferentiateOuter (fun z=>correctionProfileDensityOuter p z 0) j.succ a

def correctionProfileCurlDenOuter (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 4) : ℝ :=
  ∑ j,correctionProfileCurlOuter p a j ^ 2

def correctionProfileCurlRatioOuter (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 4)
    (j : Fin 3) : ℝ := correctionProfileCurlOuter p a j/correctionProfileCurlDenOuter p a

theorem original_correction_profile_curl_ratio_smooth
    (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 4)
    (Ω : ∀ j,ContDiffAt ℝ ∞ (fun z=>correctionProfileDensityOuter p z j) (correctionJetValue a))
    (rank : correctionProfileCurlDenOuter p a≠0) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun x=>correctionProfileCurlRatioOuter p x j) a := by
  have V := (correction_jet_value_smooth (E:=CorrectionProfileBase) 3).contDiffAt (x:=a)
  have K (i k : Fin 4) : ContDiffAt ℝ ∞
      (correctionDifferentiateOuter (fun z=>correctionProfileDensityOuter p z i) k) a :=
    (((Ω i).fderiv_right (by simp)).comp a V).clm_apply
      (correction_jet_derivative_smooth (E:=CorrectionProfileBase) 3 k).contDiffAt
  have f (j : Fin 3) : ContDiffAt ℝ ∞ (fun x=>correctionProfileCurlOuter p x j) a :=
    (K j.succ 0).sub (K 0 j.succ)
  have D : ContDiffAt ℝ ∞ (correctionProfileCurlDenOuter p) a :=
    ContDiffAt.sum (s:=Finset.univ) (fun j _=>(f j).pow 2)
  exact (f j).div D rank

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The exact differentiation rule for the actual geometric density
readback, usable before selecting a compact cutoff. This lemma is kept
separate from the rank construction to preserve transparent hypotheses. -/
theorem original_correction_profile_curl_from_literal_density
    (p : ChartParameters) (Y : H→CorrectionProfileBase) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sY : ContDiffOn ℝ ∞ Y O)
    {q : H} (hq : q∈O) (j : Fin 3) (Ω : H→Fin 4→ℝ)
    (readback : ∀ k,EqOn (fun x=>Ω x k)
      ((fun z=>correctionProfileDensityOuter p z k) ∘ actualCorrectionDirectionalJet d 3 Y) O)
    (smooth : ∀ k,DifferentiableAt ℝ (fun z=>correctionProfileDensityOuter p z k)
      (actualCorrectionDirectionalJet d 3 Y q)) :
    correctionProfileCurlOuter p (actualCorrectionDirectionalJet d 4 Y q) j =
      materialActualCurl (d 0) (d j.succ) (fun x=>Ω x 0) (fun x=>Ω x j.succ) q := by
  have W (k l : Fin 4) := original_actual_correction_finite_jet_chain d Y 3 l _ _
    hO sY (readback k) hq (smooth k)
  exact congrArg₂ (·-·) (W j.succ 0) (W 0 j.succ)

theorem original_correction_profile_denominator_from_literal_density
    (p : ChartParameters) (Y : H→CorrectionProfileBase) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sY : ContDiffOn ℝ ∞ Y O)
    {q : H} (hq : q∈O) (Ω : H→Fin 4→ℝ)
    (readback : ∀ k,EqOn (fun x=>Ω x k)
      ((fun z=>correctionProfileDensityOuter p z k) ∘ actualCorrectionDirectionalJet d 3 Y) O)
    (smooth : ∀ k,DifferentiableAt ℝ (fun z=>correctionProfileDensityOuter p z k)
      (actualCorrectionDirectionalJet d 3 Y q)) :
    correctionProfileCurlDenOuter p (actualCorrectionDirectionalJet d 4 Y q) =
      materialCurlSquare (d 0) (fun j=>d j.succ) (fun x=>Ω x 0) (fun j x=>Ω x j.succ) q := by
  unfold correctionProfileCurlDenOuter materialCurlSquare
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun x : ℝ=>x^2)
    (original_correction_profile_curl_from_literal_density p Y d hO sY hq j Ω readback smooth)

#print axioms original_correction_profile_curl_ratio_smooth
#print axioms original_correction_profile_curl_from_literal_density
#print axioms original_correction_profile_denominator_from_literal_density
end SAQG.Sections.Gravity.MaterialGramConnection
