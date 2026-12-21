import Gravity.Section09ActualCorrectionDirectionalJet

/-! Fixed registered background profiles and the current immersion share
one true finite-jet tuple. Projecting one block of this tuple commutes
with every native directional derivative; no extra evolving normal
unknown is introduced. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace SAQG.Sections.Gravity.MaterialGramConnection
variable {H E F : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def correctionJetMap {r : ℕ} (L : E→L[ℝ]F) (a : CorrectionJet E r) : CorrectionJet F r :=
  fun j=>L (a j)

theorem correctionJetMap_smooth (r : ℕ) (L : E→L[ℝ]F) :
    ContDiff ℝ ∞ (correctionJetMap (r:=r) L) :=
  contDiff_pi.mpr (fun j=>L.contDiff.comp (contDiff_apply ℝ (fun _ : Fin r→Fin 5=>E) j))

theorem original_actual_directional_jet_map
    (d : Fin 4→H) (X : H→E) (L : E→L[ℝ]F) (r : ℕ)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) :
    EqOn (actualCorrectionDirectionalJet d r (L ∘ X)) (correctionJetMap L ∘ actualCorrectionDirectionalJet d r X) O := by
  induction r with
  | zero => exact fun _ _=>rfl
  | succ r IH =>
    intro q hq
    funext j
    cases hj : j 0 using Fin.cases with
    | zero =>
      change actualCorrectionDirectionalJet d (r+1) (L ∘ X) q j=
        L (actualCorrectionDirectionalJet d (r+1) X q j)
      simp only [actualCorrectionDirectionalJet,hj,Fin.cases_zero]
      exact congrFun (IH hq) (Fin.tail j)
    | succ i =>
      let j' := Fin.tail j
      let A := fun x=>actualCorrectionDirectionalJet d r X x j'
      let B := fun x=>actualCorrectionDirectionalJet d r (L ∘ X) x j'
      have Eq : B =ᶠ[𝓝 q] L ∘ A := by
        filter_upwards [show ∀ᶠ x in 𝓝 q,x∈O from hO.mem_nhds hq] with x hx
        exact congrFun (IH hx) j'
      have S := contDiffOn_pi.mp (original_actual_directional_jet_smooth d X r hO sX) j'
      have D := ((S q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
      have W := (L.hasFDerivAt.comp q D.hasFDerivAt).fderiv
      change actualCorrectionDirectionalJet d (r+1) (L ∘ X) q j=
        L (actualCorrectionDirectionalJet d (r+1) X q j)
      simp only [actualCorrectionDirectionalJet,hj,Fin.cases_succ]
      change fderiv ℝ B q (d i)=L (fderiv ℝ A q (d i))
      rw [Eq.fderiv_eq,W]
      rfl

theorem original_actual_background_profile_is_same_jet
    (d : Fin 4→H) (X : H→E) (profile : H→F) (r : ℕ)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) (sP : ContDiffOn ℝ ∞ profile O)
    {q : H} (hq : q∈O) :
    let j := actualCorrectionDirectionalJet d r (fun x=>(X x,profile x)) q
    correctionJetMap (ContinuousLinearMap.fst ℝ E F) j=actualCorrectionDirectionalJet d r X q ∧
    correctionJetMap (ContinuousLinearMap.snd ℝ E F) j=actualCorrectionDirectionalJet d r profile q :=
  ⟨(original_actual_directional_jet_map d (fun x=>(X x,profile x)) (ContinuousLinearMap.fst ℝ E F)
    r hO (sX.prodMk sP) hq).symm,
    (original_actual_directional_jet_map d (fun x=>(X x,profile x)) (ContinuousLinearMap.snd ℝ E F)
    r hO (sX.prodMk sP) hq).symm⟩

#print axioms correctionJetMap_smooth
#print axioms original_actual_directional_jet_map
#print axioms original_actual_background_profile_is_same_jet
end SAQG.Sections.Gravity.MaterialGramConnection
