import Gravity.Section09ActualCorrectionPhysicalVelocity
import Gravity.Section09ActualCorrectionNativeCofactors

/-! True Christoffel, missing contraction and density one-form at bounded
jet order of the variable X. The Christoffel uses the literal metric
partials so this readback requires smooth, not analytic, histories. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv actualMaterialRaisedSymbols

def nativeCorrectionSlotsOuter (p : ChartParameters) (a : CorrectionJet MovingInput 2) :
    NativeCofactorSlots :=
  (fun i=>nativeCorrectionVelocityOuter p i (correctionJetValue a),
    fun i j=>nativeCorrectionSecondFormOuter p i j a)

def nativeCorrectionGramComponentOuter (p : ChartParameters) (i j : Fin 4)
    (a : CorrectionJet MovingInput 1) : ℝ :=
  targetPair p.κ (nativeCorrectionVelocityOuter p i a) (nativeCorrectionVelocityOuter p j a)

def nativeCorrectionGammaOuter (p : ChartParameters) (a : CorrectionJet MovingInput 2)
    (k i j : Fin 4) : ℝ :=
  let g := nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p a).1
  ∑ l, g⁻¹ l k * ((correctionDifferentiateOuter (nativeCorrectionGramComponentOuter p l j) i a +
    correctionDifferentiateOuter (nativeCorrectionGramComponentOuter p l i) j a -
    correctionDifferentiateOuter (nativeCorrectionGramComponentOuter p i j) l a)/2)

def nativeCorrectionCOuter (p : ChartParameters) (R : Fin 9→Tangent)
    (a : CorrectionJet MovingInput 2) : MaterialSmallMatrix :=
  nativeCorrectionMissingOuter p.κ R (nativeCorrectionSlotsOuter p a)

def nativeCorrectionDensityOuter (p : ChartParameters) (R : Fin 9→Tangent)
    (a : CorrectionJet MovingInput 3) (k : Fin 4) : ℝ :=
  let C := nativeCorrectionCOuter p R (correctionJetValue a)
  let Γ := nativeCorrectionGammaOuter p (correctionJetValue a)
  let div : Fin 4→ℝ := fun l=>
    (∑ i, correctionDifferentiateOuter (fun b=>nativeCorrectionCOuter p R b i l) i a) +
      ∑ i,∑ j,Γ l i j*C i j
  Neg.neg ((C⁻¹ *ᵥ div) k)

theorem nativeCorrectionSlotsOuter_smooth (p : ChartParameters)
    (a : CorrectionJet MovingInput 2)
    (G : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue a))) :
    ContDiffAt ℝ ∞ (nativeCorrectionSlotsOuter p) a := by
  have V (i : Fin 4) := original_native_correction_velocity_outer_smooth p i _ G
  have P := (correction_jet_value_smooth (E:=MovingInput) 1).contDiffAt (x:=a)
  have E (i : Fin 4) := (V i).comp a P
  refine (contDiffAt_pi.mpr E).prodMk (contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>?_)))
  have dV := ((V j).fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).comp a P
  have W := dV.clm_apply ((correction_jet_derivative_smooth (E:=MovingInput) 1 i).contDiffAt (x:=a))
  change ContDiffAt ℝ ∞ (fun x=>nativeCorrectionSecondFormOuter p i j x) a
  exact W.fst.prodMk (W.snd.add
    ((((E i).snd.mul (E j).snd).sub ((E j).snd.mul (E i).snd)).const_smul (1/2:ℝ)))

theorem original_native_correction_c_outer_smooth
    (p : ChartParameters) (R : Fin 9→Tangent) (a : CorrectionJet MovingInput 2)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue a)))
    (g : (nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p a).1).det≠0)
    (m : (nativeCorrectionNineNormalOuter p.κ R (nativeCorrectionSlotsOuter p a)).det≠0) :
    MaterialSmoothRows (nativeCorrectionCOuter p R) a := fun i j=>
  (original_native_correction_missing_outer_smooth p.κ R _ g m i j).comp a
    (nativeCorrectionSlotsOuter_smooth p a F)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_native_correction_slots_outer_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    (F : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) :
    nativeCorrectionSlotsOuter p (actualCorrectionDirectionalJet d 2 X q) =
      ((fun i=>targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) q),
       (fun i j=>secondForm (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) (d j) q)) := by
  apply Prod.ext
  · funext i
    change nativeCorrectionVelocityOuter p i (correctionJetValue
      (actualCorrectionDirectionalJet d 2 X q))=_
    rw [original_actual_directional_jet_value]
    exact original_native_correction_velocity_outer_exact p X d i q
      (((sX q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
      (fun j=>((F q hq).lab j).differentiableAt (by simp)) ((F q hq).compact.differentiableAt (by simp))
  · funext i j
    exact original_native_correction_second_form_outer_exact p X d i j hO sX F hq

theorem original_native_correction_gamma_outer_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    (F : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) (k i j : Fin 4) :
    nativeCorrectionGammaOuter p (actualCorrectionDirectionalJet d 2 X q) k i j =
      actualMaterialRaisedSymbols p.κ (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) d q k i j := by
  let v (i : Fin 4) := targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i)
  let g (i j : Fin 4) := inducedGram p.κ (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) (d j)
  let Ja := actualCorrectionDirectionalJet d 2 X q
  have gEq (i j : Fin 4) : EqOn (g i j)
      (nativeCorrectionGramComponentOuter p i j ∘ actualCorrectionDirectionalJet d 1 X) O := by
    intro x hx
    have VX (i : Fin 4) := original_native_correction_velocity_outer_exact p X d i x
      (((sX x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
      (fun j=>((F x hx).lab j).differentiableAt (by simp)) ((F x hx).compact.differentiableAt (by simp))
    change targetPair p.κ (v i x) (v j x) = targetPair p.κ _ _
    rw [VX,VX]
  have gSmooth (i j : Fin 4) : ContDiffAt ℝ ∞ (nativeCorrectionGramComponentOuter p i j)
      (actualCorrectionDirectionalJet d 1 X q) :=
    nativeCorrectionTargetPairContDiffAt p.κ (original_native_correction_velocity_outer_smooth p i _ (F q hq))
      (original_native_correction_velocity_outer_smooth p j _ (F q hq))
  have D (i j k : Fin 4) :
      correctionDifferentiateOuter (nativeCorrectionGramComponentOuter p i j) k Ja =
        scalarPartial (g i j) (d k) q :=
    original_actual_correction_finite_jet_chain d X 1 k _ _ hO sX (gEq i j) hq
      ((gSmooth i j).differentiableAt (by simp))
  have G : nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p Ja).1 =
      actualMaterialGramArray p.κ (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) d q := by
    rw [original_native_correction_slots_outer_exact p X d hO sX F hq]
    exact Matrix.ext (fun _ _=>targetPair_symm p.κ _ _)
  change nativeCorrectionGammaOuter p Ja k i j=_
  unfold nativeCorrectionGammaOuter
  simp only [G,D]
  unfold actualMaterialRaisedSymbols materialFirstKind
  rfl

theorem original_native_correction_density_outer_exact
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    (F : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) (k : Fin 4) :
    let lab := movingLaboratory p∘X
    let U := movingU p∘X
    let Ui := movingInv p∘X
    let N := nativeCorrectionPhysicalNormals p.κ lab U Ui d R
    let C := fun x=>actualMaterialMissingArray p.κ lab U Ui x d (N x)
    (actualMaterialGramArray p.κ lab U Ui d q).det≠0 →
    (actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q)).det≠0 →
    nativeCorrectionDensityOuter p R (actualCorrectionDirectionalJet d 3 X q) k =
      actualMaterialDensityOmega d C (actualMaterialRaisedSymbols p.κ lab U Ui d) q k := by
  intro lab U Ui N C hg hm
  let J := actualCorrectionDirectionalJet d 2 X
  have S (x : H) (hx : x∈O) := original_native_correction_slots_outer_exact p X d hO sX F hx
  have Gq : nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p (J q)).1 =
      actualMaterialGramArray p.κ lab U Ui d q := by
    rw [S q hq]
    exact (original_actual_native_moving_cofactors_exact p.κ lab U Ui d R q).1
  have Mq : nativeCorrectionNineNormalOuter p.κ R (nativeCorrectionSlotsOuter p (J q)) =
      actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q) := by
    rw [S q hq]
    exact (original_actual_native_moving_cofactors_exact p.κ lab U Ui d R q).2.1
  have Ce (x : H) (hx : x∈O) : nativeCorrectionCOuter p R (J x)=C x := by
    unfold nativeCorrectionCOuter
    rw [S x hx]
    exact (original_actual_native_moving_cofactors_exact p.κ lab U Ui d R x).2.2
  have Sm : MaterialSmoothRows (nativeCorrectionCOuter p R) (J q) :=
    original_native_correction_c_outer_smooth p R _ (by
      rw [show J q=actualCorrectionDirectionalJet d 2 X q from rfl,original_actual_directional_jet_value]
      exact F q hq) (Gq ▸ hg) (Mq ▸ hm)
  have Der (a b j : Fin 4) :
      correctionDifferentiateOuter (fun z=>nativeCorrectionCOuter p R z a b) j
          (actualCorrectionDirectionalJet d 3 X q) =
        scalarPartial (fun x=>C x a b) (d j) q :=
    original_actual_correction_finite_jet_chain d X 2 j _ _ hO sX
      (fun x hx=>congrArg (fun B : MaterialSmallMatrix=>B a b) (Ce x hx).symm)
      hq ((Sm a b).differentiableAt (by simp))
  unfold nativeCorrectionDensityOuter actualMaterialDensityOmega actualMaterialArrayDivergence
  simp only [original_actual_directional_jet_value,Der,
    original_native_correction_gamma_outer_exact p X d hO sX F hq,show nativeCorrectionCOuter p R
      (actualCorrectionDirectionalJet d 2 X q)=C q from Ce q hq]
  rfl

#print axioms nativeCorrectionSlotsOuter_smooth
#print axioms original_native_correction_c_outer_smooth
#print axioms original_native_correction_slots_outer_exact
#print axioms original_native_correction_gamma_outer_exact
#print axioms original_native_correction_density_outer_exact
end SAQG.Sections.Gravity.MaterialGramConnection
