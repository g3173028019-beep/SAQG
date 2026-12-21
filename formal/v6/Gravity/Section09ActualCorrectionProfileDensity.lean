import Gravity.Section09ActualCorrectionProfileCofactor
import Gravity.Section09ActualCorrectionCurlOuter

/-! The same varying fixed normal profile participates in the actual
derivatives of C. Gamma is the original metric connection and depends
on X alone. Omega is a third-jet law of the real paired base (X,Rref). -/
noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 1000
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv nativeCorrectionGammaOuter

def correctionProfileGammaOuter (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 2)
    (k i j : Fin 4) : ℝ := nativeCorrectionGammaOuter p (correctionProfileXJet a) k i j

def correctionProfileDensityOuter (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 3)
    (k : Fin 4) : ℝ :=
  let C := correctionProfileCOuter p (correctionJetValue a)
  let Γ := correctionProfileGammaOuter p (correctionJetValue a)
  let div : Fin 4→ℝ := fun l=>
    (∑ i,correctionDifferentiateOuter (fun b=>correctionProfileCOuter p b i l) i a) +
      ∑ i,∑ j,Γ l i j*C i j
  Neg.neg (((C⁻¹) *ᵥ div) k)

theorem original_correction_profile_c_outer_smooth
    (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 2)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue (correctionProfileXJet a))))
    (g : (nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p (correctionProfileXJet a)).1).det≠0)
    (m : (nativeCorrectionNineNormalOuter p.κ (correctionProfileReadout a)
      (nativeCorrectionSlotsOuter p (correctionProfileXJet a))).det≠0) :
    MaterialSmoothRows (correctionProfileCOuter p) a := fun i j=>
  original_correction_profile_C_smooth p.κ
    ((nativeCorrectionSlotsOuter_smooth p (correctionProfileXJet a) F).comp a
      (correction_profile_x_jet_smooth 2).contDiffAt)
    (correction_profile_readout_smooth 2).contDiffAt g m i j

theorem original_correction_profile_density_outer_smooth
    (p : ChartParameters) (a : CorrectionJet CorrectionProfileBase 3)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue (correctionProfileXJet (correctionJetValue a)))))
    (g : (nativeCorrectionTangentGram p.κ
      (nativeCorrectionSlotsOuter p (correctionProfileXJet (correctionJetValue a))).1).det≠0)
    (m : (nativeCorrectionNineNormalOuter p.κ (correctionProfileReadout (correctionJetValue a))
      (nativeCorrectionSlotsOuter p (correctionProfileXJet (correctionJetValue a)))).det≠0)
    (c : (correctionProfileCOuter p (correctionJetValue a)).det≠0) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>correctionProfileDensityOuter p x k) a := by
  let C := fun x=>correctionProfileCOuter p (correctionJetValue x)
  let Γ := fun x=>correctionProfileGammaOuter p (correctionJetValue x)
  have P := (correction_jet_value_smooth (E:=CorrectionProfileBase) 2).contDiffAt (x:=a)
  have Sm := original_correction_profile_c_outer_smooth p (correctionJetValue a) F g m
  have CS : MaterialSmoothRows C a := fun i j=>(Sm i j).comp a P
  let Ψ := correctionProfileXJet ∘ (correctionJetValue : CorrectionJet CorrectionProfileBase 3→_)
  have hΨ : ContDiffAt ℝ ∞ Ψ a := (correction_profile_x_jet_smooth 2).contDiffAt.comp a P
  have ΓS (k i j : Fin 4) : ContDiffAt ℝ ∞ (fun x=>Γ x k i j) a := by
    let G := fun u : CorrectionJet MovingInput 2=>nativeCorrectionGammaOuter p u k i j
    have hG : ContDiffAt ℝ ∞ G (Ψ a) := original_native_correction_gamma_outer_smooth p (Ψ a) F g k i j
    change ContDiffAt ℝ ∞ (G ∘ Ψ) a
    exact hG.comp a hΨ
  have D (i j k : Fin 4) : ContDiffAt ℝ ∞
      (correctionDifferentiateOuter (fun z=>correctionProfileCOuter p z i j) k) a :=
    (((Sm i j).fderiv_right (by simp)).comp a P).clm_apply
      (correction_jet_derivative_smooth (E:=CorrectionProfileBase) 2 k).contDiffAt
  have S (l : Fin 4) : ContDiffAt ℝ ∞ (fun x=>
      (∑ i,correctionDifferentiateOuter (fun b=>correctionProfileCOuter p b i l) i x) +
        ∑ i,∑ j,Γ x l i j*C x i j) a :=
    (ContDiffAt.sum (s:=Finset.univ) (fun i _=>D i l i)).add
      (ContDiffAt.sum (s:=Finset.univ) (fun i _=>ContDiffAt.sum (s:=Finset.univ)
        (fun j _=>(ΓS l i j).mul (CS i j))))
  exact ((CS.inv c).mulVec S k).neg

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_actual_correction_profile_density_exact
    (p : ChartParameters) (X : H→MovingInput) (R : H→CorrectionBackgroundProfile) (d : Fin 4→H)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O) (sR : ContDiffOn ℝ ∞ R O)
    (F : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) (k : Fin 4) :
    let lab := movingLaboratory p∘X
    let U := movingU p∘X
    let Ui := movingInv p∘X
    let N := nativeCorrectionProjectedProfile p X d R
    let C := fun x=>actualMaterialMissingArray p.κ lab U Ui x d (N x)
    (actualMaterialGramArray p.κ lab U Ui d q).det≠0 →
    (actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q)).det≠0 →
    correctionProfileDensityOuter p (actualCorrectionDirectionalJet d 3 (fun x=>(X x,R x)) q) k =
      actualMaterialDensityOmega d C (actualMaterialRaisedSymbols p.κ lab U Ui d) q k := by
  intro lab U Ui N C hg hm
  let Y := fun x=>(X x,R x)
  let J := actualCorrectionDirectionalJet d 2 Y
  let A := actualCorrectionDirectionalJet d 2 X q
  let S := nativeCorrectionSlotsOuter p A
  have XJ : correctionProfileXJet (J q)=A :=
    (original_actual_background_profile_is_same_jet d X R 2 hO sX sR hq).1
  have RJ : correctionProfileReadout (J q)=R q := rfl
  have D := original_native_correction_slots_outer_exact p X d hO sX F hq
  have Gq : nativeCorrectionTangentGram p.κ S.1=actualMaterialGramArray p.κ lab U Ui d q := by
    dsimp [S,A]
    rw [D]
    exact (original_actual_native_moving_cofactors_exact p.κ lab U Ui d (R q) q).1
  have Mq : nativeCorrectionNineNormalOuter p.κ (R q) S=
      actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q) := by
    dsimp [S,A]
    rw [D]
    exact (original_actual_native_moving_cofactors_exact p.κ lab U Ui d (R q) q).2.1
  have Cq (x : H) (hx : x∈O) : correctionProfileCOuter p (J x)=C x :=
    original_actual_correction_profile_C_exact p X R d hO sX sR F hx
  have Sm : MaterialSmoothRows (correctionProfileCOuter p) (J q) :=
    original_correction_profile_c_outer_smooth p (J q)
      (by rw [XJ,show correctionJetValue A=actualCorrectionDirectionalJet d 1 X q from
        original_actual_directional_jet_value d X 1 q]; exact F q hq)
      (by rw [XJ]; exact Gq.symm ▸ hg)
      (by rw [XJ,RJ]; exact Mq.symm ▸ hm)
  have Der (a b j : Fin 4) :
      correctionDifferentiateOuter (fun z=>correctionProfileCOuter p z a b) j
          (actualCorrectionDirectionalJet d 3 Y q) = scalarPartial (fun x=>C x a b) (d j) q :=
    original_actual_correction_finite_jet_chain d Y 2 j _ _ hO (sX.prodMk sR)
      (fun x hx=>congrArg (fun B : MaterialSmallMatrix=>B a b) (Cq x hx).symm) hq
      ((Sm a b).differentiableAt (by simp))
  have Γ (k i j : Fin 4) : correctionProfileGammaOuter p (J q) k i j =
      actualMaterialRaisedSymbols p.κ lab U Ui d q k i j := by
    unfold correctionProfileGammaOuter
    rw [XJ]
    exact original_native_correction_gamma_outer_exact p X d hO sX F hq k i j
  change correctionProfileDensityOuter p (actualCorrectionDirectionalJet d 3 Y q) k=_
  unfold correctionProfileDensityOuter actualMaterialDensityOmega actualMaterialArrayDivergence
  simp only [original_actual_directional_jet_value,show actualCorrectionDirectionalJet d 2 Y q=J q from rfl,
    Der,Cq q hq,Γ]

#print axioms original_correction_profile_c_outer_smooth
#print axioms original_correction_profile_density_outer_smooth
#print axioms original_actual_correction_profile_density_exact
end SAQG.Sections.Gravity.MaterialGramConnection
