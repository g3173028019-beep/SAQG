import Gravity.Section09ActualCorrectionProjectedNormals
import Gravity.MaterialActualComputedCSmooth

/-! The actual inverse Gram, moving nine-normal matrix, and normalized
missing contraction C as finite smooth functions of physical velocity
and second-form slots. The registered normal columns are fixed ambient
profiles projected in the same moving native geometry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 1200
open Set Matrix
open scoped BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference

abbrev NativeCofactorSlots := (Fin 4→Tangent) × (Fin 4→Fin 4→Tangent)

def nativeCorrectionNineNormalOuter (κ : ℝ) (R : Fin 9→Tangent)
    (a : NativeCofactorSlots) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j=> -2*targetPair κ (nativeCorrectionNormalProjection κ a.1 (R j))
    (a.2 (materialNineMetricPair i).1 (materialNineMetricPair i).2)

def nativeCorrectionMissingOuter (κ : ℝ) (R : Fin 9→Tangent)
    (a : NativeCofactorSlots) : MaterialSmallMatrix :=
  materialNineSymmetricCoefficients (-((fun j=>-2*targetPair κ
    (nativeCorrectionNormalProjection κ a.1 (R j)) (a.2 0 0)) ᵥ*
      (nativeCorrectionNineNormalOuter κ R a)⁻¹))

theorem original_actual_native_moving_cofactors_exact
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (d : Fin 4→H) (R : Fin 9→Tangent)
    (q : H) :
    let data : NativeCofactorSlots :=
      (fun i=>targetVelocity F U Ui (d i) q,fun i j=>secondForm F U Ui (d i) (d j) q)
    let N := nativeCorrectionPhysicalNormals κ F U Ui d R q
    nativeCorrectionTangentGram κ data.1=actualMaterialGramArray κ F U Ui d q ∧
    nativeCorrectionNineNormalOuter κ R data=actualMaterialNineNormalMatrix κ F U Ui q d N ∧
    nativeCorrectionMissingOuter κ R data=actualMaterialMissingArray κ F U Ui q d N := by
  intro data N
  exact ⟨Matrix.ext (fun _ _=>targetPair_symm κ _ _),rfl,rfl⟩

theorem nativeCorrectionTargetPairContDiffAt
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (κ : ℝ) {T S : A→Tangent} {q : A}
    (hT : ContDiffAt ℝ ∞ T q) (hS : ContDiffAt ℝ ∞ S q) :
    ContDiffAt ℝ ∞ (fun x=>targetPair κ (T x) (S x)) q := by
  let W : M3→L[ℝ]ℝ := (-κ) •
    (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)
  have C := W.contDiff.contDiffAt.comp q (hT.snd.mul hS.snd)
  have L (i : Fin 5) := contDiffAt_pi.mp hT.fst i
  have V (i : Fin 5) := contDiffAt_pi.mp hS.fst i
  have H := (((((L 0).mul (V 0)).neg.add ((L 1).mul (V 1))).add
      ((L 2).mul (V 2))).add ((L 3).mul (V 3))).add ((L 4).mul (V 4))
  exact H.add C

theorem original_native_correction_projected_normal_smooth
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (κ : ℝ) {V : A→Fin 4→Tangent} (R : Tangent) {q : A}
    (hV : ∀ i,ContDiffAt ℝ ∞ (fun x=>V x i) q)
    (hG : (nativeCorrectionTangentGram κ (V q)).det≠0) :
    ContDiffAt ℝ ∞ (fun x=>nativeCorrectionNormalProjection κ (V x) R) q := by
  let G := fun x=>nativeCorrectionTangentGram κ (V x)
  let b := fun x i=>targetPair κ R (V x i)
  have A : MaterialSmoothRows G q := fun i j=>nativeCorrectionTargetPairContDiffAt κ (hV j) (hV i)
  have hB (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>b x i) q :=
    nativeCorrectionTargetPairContDiffAt κ contDiffAt_const (hV i)
  have T (i : Fin 4) : ContDiffAt ℝ ∞ (fun x=>((G x)⁻¹ *ᵥ b x) i • V x i) q :=
    ((A.inv hG).mulVec hB i).smul (hV i)
  exact contDiffAt_const.sub (ContDiffAt.sum (s:=Finset.univ) (fun i _=>T i))

attribute [local irreducible] nativeCorrectionNormalProjection nativeCorrectionTangentGram

theorem original_native_correction_normal_matrix_outer_smooth
    (κ : ℝ) (R : Fin 9→Tangent) (a : NativeCofactorSlots)
    (hG : (nativeCorrectionTangentGram κ a.1).det≠0) :
    MaterialSmoothRows (nativeCorrectionNineNormalOuter κ R) a := by
  have V (i : Fin 4) : ContDiffAt ℝ ∞ (fun x : NativeCofactorSlots=>x.1 i) a :=
    ((contDiff_apply ℝ (fun _ : Fin 4=>Tangent) i).comp contDiff_fst).contDiffAt
  have B (i j : Fin 4) : ContDiffAt ℝ ∞ (fun x : NativeCofactorSlots=>x.2 i j) a :=
    ((contDiff_apply_apply ℝ i j).comp contDiff_snd).contDiffAt
  intro i j
  let b (x : NativeCofactorSlots) : Tangent :=
    x.2 (materialNineMetricPair i).1 (materialNineMetricPair i).2
  change ContDiffAt ℝ ∞
    (fun x=> -2*targetPair κ (nativeCorrectionNormalProjection κ x.1 (R j)) (b x)) a
  have Q : ContDiffAt ℝ ∞ b a := B (materialNineMetricPair i).1 (materialNineMetricPair i).2
  have N : ContDiffAt ℝ ∞ (fun x : NativeCofactorSlots=>nativeCorrectionNormalProjection κ x.1 (R j)) a :=
    original_native_correction_projected_normal_smooth κ (V:=Prod.fst) (R j) V hG
  exact contDiffAt_const.mul (nativeCorrectionTargetPairContDiffAt κ N Q)

theorem original_native_correction_missing_outer_smooth
    (κ : ℝ) (R : Fin 9→Tangent) (a : NativeCofactorSlots)
    (hG : (nativeCorrectionTangentGram κ a.1).det≠0)
    (hM : (nativeCorrectionNineNormalOuter κ R a).det≠0) :
    MaterialSmoothRows (nativeCorrectionMissingOuter κ R) a := by
  have V (i : Fin 4) : ContDiffAt ℝ ∞ (fun x : NativeCofactorSlots=>x.1 i) a :=
    ((contDiff_apply ℝ (fun _ : Fin 4=>Tangent) i).comp contDiff_fst).contDiffAt
  have B : ContDiffAt ℝ ∞ (fun x : NativeCofactorSlots=>x.2 0 0) a :=
    ((contDiff_apply_apply ℝ 0 0).comp contDiff_snd).contDiffAt
  let b (x : NativeCofactorSlots) (j : Fin 9) := -2*targetPair κ
    (nativeCorrectionNormalProjection κ x.1 (R j)) (x.2 0 0)
  have hB (j) : ContDiffAt ℝ ∞ (fun x=>b x j) a :=
    contDiffAt_const.mul (nativeCorrectionTargetPairContDiffAt κ
      (original_native_correction_projected_normal_smooth κ (V:=Prod.fst) (R j) V hG) B)
  have hI := (original_native_correction_normal_matrix_outer_smooth κ R a hG).inv hM
  let w (x : NativeCofactorSlots) := -(b x ᵥ* (nativeCorrectionNineNormalOuter κ R x)⁻¹)
  have W (j : Fin 9) : ContDiffAt ℝ ∞ (fun x=>w x j) a := by
    change ContDiffAt ℝ ∞ (fun x=>-(∑ i,b x i*((nativeCorrectionNineNormalOuter κ R x)⁻¹) i j)) a
    exact (ContDiffAt.sum (s:=Finset.univ) (fun i _=>(hB i).mul (hI i j))).neg
  exact materialNineSymmetricCoefficients_smooth w a W

#print axioms original_actual_native_moving_cofactors_exact
#print axioms nativeCorrectionTargetPairContDiffAt
#print axioms original_native_correction_projected_normal_smooth
#print axioms original_native_correction_normal_matrix_outer_smooth
#print axioms original_native_correction_missing_outer_smooth
end SAQG.Sections.Gravity.MaterialGramConnection
