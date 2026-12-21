import Gravity.Section09ActualCorrectionDensityOuter
import Gravity.MaterialActualTameMetricExpression

/-! The actual density curl and its positive square denominator are a
readout of the fourth X-jet, with no independent curl profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1000
open Set Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingLaboratory movingU movingInv

theorem original_native_correction_gamma_outer_smooth
    (p : ChartParameters) (a : CorrectionJet MovingInput 2)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue a)))
    (g : (nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p a).1).det≠0)
    (k i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>nativeCorrectionGammaOuter p x k i j) a := by
  let G := fun x=>nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p x).1
  have S := nativeCorrectionSlotsOuter_smooth p a F
  have GG : MaterialSmoothRows G a := fun i j=>nativeCorrectionTargetPairContDiffAt p.κ
    ((contDiffAt_pi.mp S.fst) j) ((contDiffAt_pi.mp S.fst) i)
  have Gim := GG.inv g
  have Sm (i j : Fin 4) : ContDiffAt ℝ ∞ (nativeCorrectionGramComponentOuter p i j)
      (correctionJetValue a) := nativeCorrectionTargetPairContDiffAt p.κ
    (original_native_correction_velocity_outer_smooth p i _ F)
    (original_native_correction_velocity_outer_smooth p j _ F)
  have D (i j k : Fin 4) : ContDiffAt ℝ ∞
      (correctionDifferentiateOuter (nativeCorrectionGramComponentOuter p i j) k) a :=
    (((Sm i j).fderiv_right (by simp)).comp a (correction_jet_value_smooth (E:=MovingInput) 1).contDiffAt).clm_apply
      (correction_jet_derivative_smooth (E:=MovingInput) 1 k).contDiffAt
  exact ContDiffAt.sum (s:=Finset.univ) (fun l _=>
    (Gim l k).mul ((((D l j i).add (D l i j)).sub (D i j l)).div_const 2))

theorem original_native_correction_density_outer_smooth
    (p : ChartParameters) (R : Fin 9→Tangent) (a : CorrectionJet MovingInput 3)
    (F : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue (correctionJetValue a))))
    (g : (nativeCorrectionTangentGram p.κ (nativeCorrectionSlotsOuter p (correctionJetValue a)).1).det≠0)
    (m : (nativeCorrectionNineNormalOuter p.κ R (nativeCorrectionSlotsOuter p (correctionJetValue a))).det≠0)
    (c : (nativeCorrectionCOuter p R (correctionJetValue a)).det≠0) (k : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>nativeCorrectionDensityOuter p R x k) a := by
  let C := fun x=>nativeCorrectionCOuter p R (correctionJetValue x)
  let Γ := fun x=>nativeCorrectionGammaOuter p (correctionJetValue x)
  have P := (correction_jet_value_smooth (E:=MovingInput) 2).contDiffAt (x:=a)
  have Sm := original_native_correction_c_outer_smooth p R (correctionJetValue a) F g m
  have CS : MaterialSmoothRows C a := fun i j=>(Sm i j).comp a P
  have ΓS (k i j : Fin 4) : ContDiffAt ℝ ∞ (fun x=>Γ x k i j) a :=
    (original_native_correction_gamma_outer_smooth p _ F g k i j).comp a P
  have D (i j k : Fin 4) : ContDiffAt ℝ ∞
      (correctionDifferentiateOuter (fun z=>nativeCorrectionCOuter p R z i j) k) a :=
    ((((Sm i j).fderiv_right (by simp)).comp a P)).clm_apply
      (correction_jet_derivative_smooth (E:=MovingInput) 2 k).contDiffAt
  have S (l : Fin 4) : ContDiffAt ℝ ∞ (fun x=>
      (∑ i, correctionDifferentiateOuter (fun b=>nativeCorrectionCOuter p R b i l) i x) +
        ∑ i,∑ j,Γ x l i j*C x i j) a :=
    (ContDiffAt.sum (s:=Finset.univ) (fun i _=>D i l i)).add
      (ContDiffAt.sum (s:=Finset.univ) (fun i _=>ContDiffAt.sum (s:=Finset.univ)
        (fun j _=>(ΓS l i j).mul (CS i j))))
  exact ((CS.inv c).mulVec S k).neg

def nativeCorrectionCurlOuter (p : ChartParameters) (R : Fin 9→Tangent)
    (a : CorrectionJet MovingInput 4) (i : Fin 3) : ℝ :=
  correctionDifferentiateOuter (fun z=>nativeCorrectionDensityOuter p R z i.succ) 0 a -
    correctionDifferentiateOuter (fun z=>nativeCorrectionDensityOuter p R z 0) i.succ a

def nativeCorrectionCurlRatioOuter (p : ChartParameters) (R : Fin 9→Tangent)
    (a : CorrectionJet MovingInput 4) (i : Fin 3) : ℝ :=
  nativeCorrectionCurlOuter p R a i / ∑ j,(nativeCorrectionCurlOuter p R a j)^2

attribute [local irreducible] actualMaterialGramArray actualMaterialNineNormalMatrix
  actualMaterialMissingArray nativeCorrectionSlotsOuter nativeCorrectionTangentGram
  nativeCorrectionNineNormalOuter nativeCorrectionPhysicalNormals nativeCorrectionCOuter
  nativeCorrectionDensityOuter actualMaterialDensityOmega
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exact_curl_from_actual_density_jet
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    {q : H} (hq : q∈O) (i : Fin 3) (Ω : H→Fin 4→ℝ)
    (readback : ∀ j, EqOn (fun x=>Ω x j)
      ((fun z=>nativeCorrectionDensityOuter p R z j) ∘ actualCorrectionDirectionalJet d 3 X) O)
    (smooth : ∀ j,DifferentiableAt ℝ (fun z=>nativeCorrectionDensityOuter p R z j)
      (actualCorrectionDirectionalJet d 3 X q)) :
    nativeCorrectionCurlOuter p R (actualCorrectionDirectionalJet d 4 X q) i =
      materialActualCurl (d 0) (d i.succ) (fun x=>Ω x 0) (fun x=>Ω x i.succ) q := by
  have W (j t : Fin 4) := original_actual_correction_finite_jet_chain d X 3 t _ _
    hO sX (readback j) hq (smooth j)
  exact congrArg₂ (·-·) (W i.succ 0) (W 0 i.succ)

theorem actual_density_regular_jet_at_point
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (R : Fin 9→Tangent)
    {O : Set H} (hO : IsOpen O) (sX : ContDiffOn ℝ ∞ X O)
    (F : ∀ x∈O,MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) (X x))
    {q : H} (hq : q∈O) :
    let lab := movingLaboratory p∘X
    let U := movingU p∘X
    let Ui := movingInv p∘X
    let N := nativeCorrectionPhysicalNormals p.κ lab U Ui d R
    let C := fun x=>actualMaterialMissingArray p.κ lab U Ui x d (N x)
    (actualMaterialGramArray p.κ lab U Ui d q).det≠0 →
    (actualMaterialNineNormalMatrix p.κ lab U Ui q d (N q)).det≠0 →
    (C q).det≠0 →
    ∀ j, DifferentiableAt ℝ (fun z=>nativeCorrectionDensityOuter p R z j)
      (actualCorrectionDirectionalJet d 3 X q) := by
  intro lab U Ui N C g m c j
  let J := actualCorrectionDirectionalJet d 2 X q
  let K := actualCorrectionDirectionalJet d 3 X q
  let S := nativeCorrectionSlotsOuter p J
  let actual : NativeCofactorSlots :=
      (fun i=>targetVelocity lab U Ui (d i) q,fun i j=>secondForm lab U Ui (d i) (d j) q)
  have H : S=actual := original_native_correction_slots_outer_exact p X d hO sX F hq
  have E := original_actual_native_moving_cofactors_exact p.κ lab U Ui d R q
  have Bg : (nativeCorrectionTangentGram p.κ S.1).det≠0 := by
    rw [H]
    exact E.1.symm ▸ g
  have Bm : (nativeCorrectionNineNormalOuter p.κ R S).det≠0 := by
    rw [H]
    exact E.2.1.symm ▸ m
  have Bc : (nativeCorrectionCOuter p R J).det≠0 := by
    unfold nativeCorrectionCOuter
    change (nativeCorrectionMissingOuter p.κ R S).det≠0
    rw [H]
    exact E.2.2.symm ▸ c
  have read : correctionJetValue K=J := original_actual_directional_jet_value d X 2 q
  have base : correctionNativeBase (correctionJetValue (correctionJetValue K)) = X q := by
    rw [read,show correctionJetValue J=actualCorrectionDirectionalJet d 1 X q from
      original_actual_directional_jet_value d X 1 q]
    rfl
  have gf : MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p)
      (correctionNativeBase (correctionJetValue (correctionJetValue K))) := base ▸ F q hq
  exact (original_native_correction_density_outer_smooth p R K gf
    (by rw [read]; exact Bg) (by rw [read]; exact Bm) (by rw [read]; exact Bc) j).differentiableAt (by simp)

#print axioms original_native_correction_gamma_outer_smooth
#print axioms original_native_correction_density_outer_smooth
#print axioms exact_curl_from_actual_density_jet
#print axioms actual_density_regular_jet_at_point
end SAQG.Sections.Gravity.MaterialGramConnection
