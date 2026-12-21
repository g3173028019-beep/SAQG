import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Fin.Tuple.Basic

/-! Native fixed-direction jets: these are the actual directional
derivatives, not independent regularized base inputs. Adding a derivative
of a smooth finite-jet readout uses the next jet by the ordinary chain
rule on an open set, including all mixed components. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H E F : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev CorrectionJet (E : Type*) (r : ℕ) := (Fin r→Fin 5)→E

def actualCorrectionDirectionalJet (d : Fin 4→H) :
    (r : ℕ) → (H→E) → H → CorrectionJet E r
  | 0, X, q, _ => X q
  | r+1, X, q, j => Fin.cases
      (actualCorrectionDirectionalJet d r X q (Fin.tail j))
      (fun i=>fderiv ℝ (fun x=>actualCorrectionDirectionalJet d r X x (Fin.tail j))
         q (d i)) (j 0)

def correctionJetValue {r : ℕ} (a : CorrectionJet E (r+1)) : CorrectionJet E r :=
  fun j=>a (Fin.cons 0 j)

def correctionJetDerivative {r : ℕ} (i : Fin 4) (a : CorrectionJet E (r+1)) :
    CorrectionJet E r := fun j=>a (Fin.cons i.succ j)

theorem correction_jet_value_smooth (r : ℕ) :
    ContDiff ℝ ∞ (correctionJetValue : CorrectionJet E (r+1)→CorrectionJet E r) :=
  contDiff_pi.mpr (fun j=>by
    change ContDiff ℝ ∞ (fun (a : CorrectionJet E (r+1))=>a (Fin.cons 0 j))
    exact contDiff_apply ℝ (fun _ : Fin (r+1)→Fin 5=>E) (Fin.cons 0 j))

theorem correction_jet_derivative_smooth (r : ℕ) (i : Fin 4) :
    ContDiff ℝ ∞ (correctionJetDerivative i : CorrectionJet E (r+1)→CorrectionJet E r) :=
  contDiff_pi.mpr (fun j=>by
    change ContDiff ℝ ∞ (fun (a : CorrectionJet E (r+1))=>a (Fin.cons i.succ j))
    exact contDiff_apply ℝ (fun _ : Fin (r+1)→Fin 5=>E) (Fin.cons i.succ j))

theorem original_actual_directional_jet_value (d : Fin 4→H) (X : H→E) (r : ℕ) (q : H) :
    correctionJetValue (actualCorrectionDirectionalJet d (r+1) X q) =
      actualCorrectionDirectionalJet d r X q := by
  funext j
  simp [correctionJetValue,actualCorrectionDirectionalJet,Fin.tail_cons]

theorem original_actual_directional_jet_smooth (d : Fin 4→H) (X : H→E) (r : ℕ)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) :
    ContDiffOn ℝ ∞ (actualCorrectionDirectionalJet d r X) O := by
  induction r with
  | zero => exact contDiffOn_pi.mpr (fun _=>sX)
  | succ r IH =>
    apply contDiffOn_pi.mpr
    intro j
    have hJ := contDiffOn_pi.mp IH (Fin.tail j)
    unfold actualCorrectionDirectionalJet
    cases hx : j 0 using Fin.cases with
    | zero => simpa only [hx, Fin.cases_zero] using hJ
    | succ i =>
      simpa only [hx, Fin.cases_succ] using
        ((hJ.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const :
          ContDiffOn ℝ ∞ (fun q=>fderiv ℝ (fun x=>actualCorrectionDirectionalJet d r X x
            (Fin.tail j)) q (d i)) O)

theorem original_actual_directional_jet_derivative (d : Fin 4→H) (X : H→E)
    (r : ℕ) (i : Fin 4) (q : H)
    (dJ : DifferentiableAt ℝ (actualCorrectionDirectionalJet d r X) q) :
    correctionJetDerivative i (actualCorrectionDirectionalJet d (r+1) X q) =
      fderiv ℝ (actualCorrectionDirectionalJet d r X) q (d i) := by
  funext j
  let p := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin r→Fin 5=>E) j
  have D := (p.hasFDerivAt.comp q dJ.hasFDerivAt).fderiv
  have D' := congrArg (fun a : H→L[ℝ]E=>a (d i)) D
  change fderiv ℝ (fun x=>actualCorrectionDirectionalJet d r X x j) q (d i) =
    fderiv ℝ (actualCorrectionDirectionalJet d r X) q (d i) j at D'
  simpa [correctionJetDerivative,actualCorrectionDirectionalJet,Fin.tail_cons] using D'

def correctionDifferentiateOuter {r : ℕ} (B : CorrectionJet E r→F)
    (i : Fin 4) (J : CorrectionJet E (r+1)) : F :=
  fderiv ℝ B (correctionJetValue J) (correctionJetDerivative i J)

theorem original_correction_differentiate_outer_smooth (r : ℕ)
    (B : CorrectionJet E r→F) (i : Fin 4) {A : Set (CorrectionJet E r)}
    (hA : IsOpen A) (sB : ContDiffOn ℝ ∞ B A) :
    ContDiffOn ℝ ∞ (correctionDifferentiateOuter (r:=r) B i) (correctionJetValue ⁻¹' A) := by
  have D := (sB.fderiv_of_isOpen hA (by simp)).comp
    (correction_jet_value_smooth (E:=E) r).contDiffOn
    (show MapsTo correctionJetValue (correctionJetValue ⁻¹' A) A from fun _ hx=>hx)
  exact D.clm_apply (correction_jet_derivative_smooth r i).contDiffOn

theorem original_actual_correction_finite_jet_chain (d : Fin 4→H) (X : H→E)
    (r : ℕ) (i : Fin 4) (B : CorrectionJet E r→F) (f : H→F)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    (eq : EqOn f (B ∘ actualCorrectionDirectionalJet d r X) O)
    {q : H} (hq : q∈O) (sB : DifferentiableAt ℝ B (actualCorrectionDirectionalJet d r X q)) :
    correctionDifferentiateOuter B i (actualCorrectionDirectionalJet d (r+1) X q) =
      fderiv ℝ f q (d i) := by
  have D := ((original_actual_directional_jet_smooth d X r hO sX q hq).contDiffAt
    (hO.mem_nhds hq)).differentiableAt (by simp)
  have S := (sB.hasFDerivAt.comp q D.hasFDerivAt).fderiv
  have G : f =ᶠ[𝓝 q] B ∘ actualCorrectionDirectionalJet d r X := by
    filter_upwards [show ∀ᶠ x in 𝓝 q,x∈O from hO.mem_nhds hq] with x hx
    exact eq hx
  unfold correctionDifferentiateOuter
  rw [original_actual_directional_jet_value,original_actual_directional_jet_derivative _ _ _ _ _ D,
    G.fderiv_eq,S]
  rfl

#print axioms original_actual_directional_jet_value
#print axioms original_actual_directional_jet_smooth
#print axioms original_actual_directional_jet_derivative
#print axioms original_correction_differentiate_outer_smooth
#print axioms original_actual_correction_finite_jet_chain
end SAQG.Sections.Gravity.MaterialGramConnection
