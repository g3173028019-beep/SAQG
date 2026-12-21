import Gravity.Section09ActualCorrectionMovingMark
import Gravity.Section09ActualCorrectionPhysicalVelocity

/-! Finite smooth outer law for the actual varying-history axial
cofactor: no separately supplied P/Q field is used by the readback. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingActualMark

def correctionNativeJetVelocity (a : CorrectionJet MovingInput 1) (i : Fin 4) : MovingInput :=
  a (Fin.cons i.succ Fin.elim0)

def correctionNativeMarkSeed (a : CorrectionJet MovingInput 1) : MovingInput×MovingInput :=
  (correctionNativeBase a,correctionNativeJetVelocity a 3)

def correctionNativeMarkPOuter (p : ChartParameters) (a : CorrectionJet MovingInput 1) :
    MovingInput→L[ℝ]ℝ := covectorP (movingActualMark p) (correctionNativeMarkSeed a)

def correctionNativeMarkSOuter (p : ChartParameters) (a : CorrectionJet MovingInput 1) :
    MovingInput→L[ℝ]ℝ := covectorS (movingActualMark p) (correctionNativeMarkSeed a)

def correctionNativeMarkQOuter (p : ChartParameters) (a : CorrectionJet MovingInput 2) :
    MovingInput→L[ℝ]ℝ :=
  correctionNativeMarkSOuter p (correctionJetValue a) -
    correctionDifferentiateOuter (correctionNativeMarkPOuter p) 3 a

def correctionNativeAxialDenOuter (p : ChartParameters) (a : CorrectionJet MovingInput 2) : ℝ :=
  let P := correctionNativeMarkPOuter p (correctionJetValue a)
  let Q := correctionNativeMarkQOuter p a
  let t := correctionNativeJetVelocity (correctionJetValue a) 0
  let z := correctionNativeJetVelocity (correctionJetValue a) 2
  P t * Q z-P z * Q t

def correctionNativeAxialFactorOuter (p : ChartParameters) (i : Fin 4)
    (a : CorrectionJet MovingInput 2) : ℝ :=
  let P := correctionNativeMarkPOuter p (correctionJetValue a)
  if i=0 then -(P (correctionNativeJetVelocity (correctionJetValue a) 2))/correctionNativeAxialDenOuter p a
  else if i=2 then P (correctionNativeJetVelocity (correctionJetValue a) 0)/correctionNativeAxialDenOuter p a
  else 0

theorem correction_native_mark_seed_smooth : ContDiff ℝ ∞ correctionNativeMarkSeed :=
  (contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) _).prodMk
    (contDiff_apply ℝ (fun _ : Fin 1→Fin 5=>MovingInput) _)

theorem correction_native_mark_covectors_smooth
    (p : ChartParameters) (a : CorrectionJet MovingInput 1)
    (hM : ContDiffAt ℝ ∞ (movingActualMark p) (correctionNativeMarkSeed a)) :
    ContDiffAt ℝ ∞ (correctionNativeMarkPOuter p) a ∧
      ContDiffAt ℝ ∞ (correctionNativeMarkSOuter p) a := by
  have D := (hM.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp a correction_native_mark_seed_smooth.contDiffAt
  exact ⟨D.clm_comp contDiffAt_const,D.clm_comp contDiffAt_const⟩

theorem original_native_axial_factor_outer_smooth
    (p : ChartParameters) (i : Fin 4) (a : CorrectionJet MovingInput 2)
    (hM : ContDiffAt ℝ ∞ (movingActualMark p) (correctionNativeMarkSeed (correctionJetValue a)))
    (hD : correctionNativeAxialDenOuter p a≠0) :
    ContDiffAt ℝ ∞ (correctionNativeAxialFactorOuter p i) a := by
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
  have Δ : ContDiffAt ℝ ∞ (correctionNativeAxialDenOuter p) a :=
    ((Pj 0).mul (Qj 2)).sub ((Pj 2).mul (Qj 0))
  by_cases H : i=0
  · have eq : correctionNativeAxialFactorOuter p i =
        fun x=> -correctionNativeMarkPOuter p (J x) (V (J x) 2) / correctionNativeAxialDenOuter p x := by
      funext x
      unfold correctionNativeAxialFactorOuter
      rw [ite_eq_left H]
    rw [eq]
    exact (Pj 2).neg.div Δ hD
  · by_cases H' : i=2
    · have eq : correctionNativeAxialFactorOuter p i =
          fun x=>correctionNativeMarkPOuter p (J x) (V (J x) 0) / correctionNativeAxialDenOuter p x := by
        funext x
        unfold correctionNativeAxialFactorOuter
        rw [ite_eq_right H,ite_eq_left H']
      rw [eq]
      exact (Pj 0).div Δ hD
    · have eq : correctionNativeAxialFactorOuter p i = fun _=>0 := by
        funext x
        unfold correctionNativeAxialFactorOuter
        rw [ite_eq_right H,ite_eq_right H']
      rw [eq]
      exact contDiffAt_const

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem correction_native_mark_seed_exact (X : H→MovingInput) (d : Fin 4→H) (q : H) :
    correctionNativeMarkSeed (actualCorrectionDirectionalJet d 1 X q) = actualMovingMarkJet X (d 3) q := by
  apply Prod.ext
  · rfl
  · change actualCorrectionDirectionalJet d 1 X q (Fin.cons (Fin.succ (3:Fin 4)) Fin.elim0)=_
    rfl

theorem original_native_axial_factor_outer_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    {q : H} (hq : q∈O) (hM : ContDiffAt ℝ ∞ (movingActualMark p) (actualMovingMarkJet X (d 3) q))
    (i : Fin 4) :
    correctionNativeAxialDenOuter p (actualCorrectionDirectionalJet d 2 X q)=actualMovingMarkAxialDet p X d q ∧
    correctionNativeAxialFactorOuter p i (actualCorrectionDirectionalJet d 2 X q)=actualMovingMarkAxialFactor p X d q i := by
  let J := actualCorrectionDirectionalJet d 2 X q
  have P (x : H) : correctionNativeMarkPOuter p (actualCorrectionDirectionalJet d 1 X x) =
      actualMovingMarkP p X (d 3) x := by
    unfold correctionNativeMarkPOuter actualMovingMarkP
    rw [correction_native_mark_seed_exact]
  have S : correctionNativeMarkSOuter p (actualCorrectionDirectionalJet d 1 X q) =
      actualMovingMarkS p X (d 3) q := by
    unfold correctionNativeMarkSOuter actualMovingMarkS
    rw [correction_native_mark_seed_exact]
  have PS := correction_native_mark_covectors_smooth p (actualCorrectionDirectionalJet d 1 X q)
    (by rwa [correction_native_mark_seed_exact])
  have Q : correctionNativeMarkQOuter p J = actualMovingMarkQ p X (d 3) q := by
    unfold correctionNativeMarkQOuter actualMovingMarkQ
    have D := original_actual_correction_finite_jet_chain d X 1 3 (correctionNativeMarkPOuter p)
      (actualMovingMarkP p X (d 3)) hO sX (fun x _=>(P x).symm) hq
      (PS.1.differentiableAt (by simp))
    simp only [J,original_actual_directional_jet_value,S,D]
  have V (i : Fin 4) : correctionNativeJetVelocity (actualCorrectionDirectionalJet d 1 X q) i =
      fderiv ℝ X q (d i) := by simp [correctionNativeJetVelocity,actualCorrectionDirectionalJet]
  have A : correctionNativeAxialDenOuter p J=actualMovingMarkAxialDet p X d q := by
    unfold correctionNativeAxialDenOuter actualMovingMarkAxialDet
    simp only [show correctionJetValue J=actualCorrectionDirectionalJet d 1 X q from
      original_actual_directional_jet_value d X 1 q,P,Q,V]
  refine ⟨A,?_⟩
  change correctionNativeAxialFactorOuter p i J = _
  unfold correctionNativeAxialFactorOuter actualMovingMarkAxialFactor
  simp only [show correctionJetValue J=actualCorrectionDirectionalJet d 1 X q from
    original_actual_directional_jet_value d X 1 q,P,V,A]

#print axioms correction_native_mark_seed_smooth
#print axioms correction_native_mark_covectors_smooth
#print axioms original_native_axial_factor_outer_smooth
#print axioms correction_native_mark_seed_exact
#print axioms original_native_axial_factor_outer_exact
end SAQG.Sections.Gravity.MaterialGramConnection
