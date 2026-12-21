import Gravity.Section09ActualCorrectionDirectionalJet
import Gravity.Section09ForwardNativeInput
import Gravity.MaterialActualMissingNormal

/-! Native velocity and covariant second forms of the varying material
history. The fixed target chart is evaluated at the true moving offset
X(q); its directional jet is differentiated by the exact chain rule. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 625000
open Set Matrix
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv

private def noDirection : Fin 0→Fin 5 := Fin.elim0

def correctionNativeBase {r : ℕ} (a : CorrectionJet MovingInput r) : MovingInput :=
  a (fun _=>0)

def nativeCorrectionVelocityOuter (p : ChartParameters) (i : Fin 4)
    (a : CorrectionJet MovingInput 1) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
    (a (Fin.cons i.succ noDirection)) (correctionNativeBase a)

theorem original_native_correction_velocity_outer_smooth
    (p : ChartParameters) (i : Fin 4) (a : CorrectionJet MovingInput 1)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase a)) :
    ContDiffAt ℝ ∞ (nativeCorrectionVelocityOuter p i) a := by
  have b : ContDiffAt ℝ ∞ (correctionNativeBase (r:=1)) a :=
    (contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) (fun _=>0)).contDiffAt
  have d : ContDiffAt ℝ ∞ (fun x : CorrectionJet MovingInput 1=>x (Fin.cons i.succ noDirection)) a :=
    (contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) (Fin.cons i.succ noDirection)).contDiffAt
  have hL (j : Fin 5) := (((F.lab j).fderiv_right (by simp)).comp a b).clm_apply d
  have hU := ((F.compact.fderiv_right (by simp)).comp a b).clm_apply d
  have hI := F.inverse.comp a b
  exact (contDiffAt_pi.mpr hL).prodMk (hI.mul hU)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_native_correction_velocity_outer_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (i : Fin 4) (q : H)
    (hX : DifferentiableAt ℝ X q)
    (hL : ∀ j,DifferentiableAt ℝ (fun x=>movingLaboratory p x j) (X q))
    (hU : DifferentiableAt ℝ (movingU p) (X q)) :
    nativeCorrectionVelocityOuter p i (actualCorrectionDirectionalJet d 1 X q) =
      targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) q := by
  have b : correctionNativeBase (actualCorrectionDirectionalJet d 1 X q)=X q := by
    rfl
  have v : actualCorrectionDirectionalJet d 1 X q (Fin.cons i.succ noDirection) =
      fderiv ℝ X q (d i) := by
    simp [actualCorrectionDirectionalJet]
  unfold nativeCorrectionVelocityOuter
  rw [b,v]
  apply Prod.ext
  · funext j
    change fderiv ℝ (fun x=>movingLaboratory p x j) (X q) (fderiv ℝ X q (d i)) =
        fderiv ℝ (fun x=>movingLaboratory p (X x) j) q (d i)
    have D := ((hL j).hasFDerivAt.comp q hX.hasFDerivAt).fderiv
    exact (congrArg (fun L : H→L[ℝ]ℝ=>L (d i)) D).symm
  · change movingInv p (X q) * fderiv ℝ (movingU p) (X q) (fderiv ℝ X q (d i)) =
      movingInv p (X q) * fderiv ℝ (movingU p∘X) q (d i)
    rw [(hU.hasFDerivAt.comp q hX.hasFDerivAt).fderiv]
    rfl

def nativeCorrectionSecondFormOuter (p : ChartParameters) (i j : Fin 4)
    (a : CorrectionJet MovingInput 2) : Tangent :=
  let Vi := nativeCorrectionVelocityOuter p i (correctionJetValue a)
  let Vj := nativeCorrectionVelocityOuter p j (correctionJetValue a)
  let W := correctionDifferentiateOuter (nativeCorrectionVelocityOuter p j) i a
  (W.1,compactCovRate Vi.2 Vj.2 W.2)

theorem original_native_correction_second_form_outer_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (i j : Fin 4)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    (sG : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) :
    nativeCorrectionSecondFormOuter p i j (actualCorrectionDirectionalJet d 2 X q) =
      secondForm (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) (d j) q := by
  let V (k : Fin 4) := targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d k)
  have eq (k : Fin 4) : EqOn (V k) (nativeCorrectionVelocityOuter p k ∘ actualCorrectionDirectionalJet d 1 X) O := by
    intro x hx
    exact (original_native_correction_velocity_outer_exact p X d k x
      (((sX x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      (fun j=>((sG x hx).lab j).differentiableAt (by simp))
      ((sG x hx).compact.differentiableAt (by simp))).symm
  have S (k : Fin 4) : ContDiffAt ℝ ∞ (nativeCorrectionVelocityOuter p k)
      (actualCorrectionDirectionalJet d 1 X q) :=
    original_native_correction_velocity_outer_smooth p k _ (sG q hq)
  have sV : DifferentiableAt ℝ (V j) q := by
    have D := (S j).differentiableAt (by simp)
    have J := ((original_actual_directional_jet_smooth d X 1 hO sX q hq).contDiffAt
      (hO.mem_nhds hq)).differentiableAt (by simp)
    exact (D.comp q J).congr_of_eventuallyEq (by
      filter_upwards [show ∀ᶠ x in 𝓝 q,x∈O from hO.mem_nhds hq] with x hx
      exact eq j hx)
  have W := original_actual_correction_finite_jet_chain d X 1 i _ (V j) hO sX (eq j) hq
    ((S j).differentiableAt (by simp))
  have P (k : Fin 5) : (fderiv ℝ (V j) q (d i)).1 k =
      fderiv ℝ (fun x=>(V j x).1 k) q (d i) := by
    let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 5=>ℝ) k).comp
      (ContinuousLinearMap.fst ℝ Laboratory M3)
    exact (congrArg (fun f : H→L[ℝ]ℝ=>f (d i)) (L.hasFDerivAt.comp q sV.hasFDerivAt).fderiv).symm
  have C : (fderiv ℝ (V j) q (d i)).2 =
      fderiv ℝ (fun x=>(V j x).2) q (d i) := by
    let L := ContinuousLinearMap.snd ℝ Laboratory M3
    exact (congrArg (fun f : H→L[ℝ]M3=>f (d i)) (L.hasFDerivAt.comp q sV.hasFDerivAt).fderiv).symm
  have Ei : nativeCorrectionVelocityOuter p i (actualCorrectionDirectionalJet d 1 X q)=V i q :=
    (eq i hq).symm
  have Ej : nativeCorrectionVelocityOuter p j (actualCorrectionDirectionalJet d 1 X q)=V j q :=
    (eq j hq).symm
  unfold nativeCorrectionSecondFormOuter
  simp only [original_actual_directional_jet_value,W,Ei,Ej]
  change ((fderiv ℝ (V j) q (d i)).1, compactCovRate (V i q).2 (V j q).2
    (fderiv ℝ (V j) q (d i)).2) = _
  rw [C,show (fderiv ℝ (V j) q (d i)).1 = _ from funext P]
  rfl

#print axioms original_native_correction_velocity_outer_smooth
#print axioms original_native_correction_velocity_outer_exact
#print axioms original_native_correction_second_form_outer_exact
end SAQG.Sections.Gravity.MaterialGramConnection
