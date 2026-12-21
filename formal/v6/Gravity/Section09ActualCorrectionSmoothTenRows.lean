import Gravity.Section09ActualCorrectionSmoothMetricRows
import Gravity.Section09ActualCorrectionSmoothGeometricRows

/-! The computed C and nine normal repair of the actual smooth
immersion meet all ten metric rows, without postulating any tangential
contracted-curvature kernel or an analytic immersion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1400
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
attribute [local irreducible] Matrix.det actualMaterialGeometricDisplacement
  actualMaterialGeometricNormalCorrection actualMaterialNormalTest actualMaterialMissingArray
  actualMaterialLocalMetricTest actualMaterialScalarLift actualMaterialXiCovariant
  actualMaterialRaisedSymbols materialMetricVariation materialTangentMetricVariation

private theorem symmetric_trace_twice (C D P : MaterialSmallMatrix)
    (hC : ∀ i j,C i j=C j i)
    (r : (∑ i,∑ j,C i j*D i j)=(∑ i,∑ j,C i j*P i j)/2) :
    (∑ i,∑ j,C i j*(D i j+D j i))=∑ i,∑ j,C i j*P i j := by
  have flip : (∑ i,∑ j,C i j*D j i)=∑ i,∑ j,C i j*D i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hC j i]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [flip,r]
  ring


/-- Split the trace proof at the *unspecialized* covector.
This keeps inversion of the nine-row matrix out of the finite sums. -/
private theorem lift_trace (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3)
    (q : H) (d : Fin 4→H) (X : H→Fin 4→ℝ) (C P : MaterialSmallMatrix)
    (g : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Ui d x).det≠0)
    (sym : ∀ i j,C i j=C j i)
    (scalar : (∑ i, ∑ j, C i j * actualMaterialXiCovariant d
      (actualMaterialRaisedSymbols κ F U Ui d) X q i j) = (∑ i, ∑ j,C i j*P i j)/2) :
    (∑ i, ∑ j,C i j * materialTangentMetricVariation κ F U Ui d
       (actualMaterialRaisedTangent κ F U Ui d X) i j q) = ∑ i,∑ j,C i j*P i j := by
  simp_rw [original_actual_material_tangent_variation_from_raised_symbols κ F U Ui d X g]
  exact symmetric_trace_twice C (Matrix.of fun i j => actualMaterialXiCovariant d
    (actualMaterialRaisedSymbols κ F U Ui d) X q i j) P sym scalar

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
private theorem half_read (C h : H → MaterialSmallMatrix) (q : H) :
    actualMaterialPrescribedHalfTrace C h q = (∑ i,∑ j, C q i j * h q i j)/2 := rfl

private theorem contract_read (κ : ℝ) (F : H→Laboratory) (U Ui : H→M3) (q : H)
    (d : Fin 4→H) (W : Tangent) (C : MaterialSmallMatrix)
    (hz : (∑ i, ∑ j,C i j * actualMaterialNormalTensor κ F U Ui q d W i j)=0) :
    (∑ i, ∑ j,C i j * ((-2)*targetPair κ W (secondForm F U Ui (d i) (d j) q)))=0 := by
  unfold actualMaterialNormalTensor at hz
  simp only [Matrix.of_apply] at hz
  exact hz

private theorem finish_rows
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix)
    (g : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Ui d x).det≠0)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (hsym : ∀ i j,h q i j=h q j i)
    (X : H→Fin 4→ℝ)
    (scalar : (∑ i,∑ j,actualMaterialMissingArray κ F U Ui q d (N q) i j *
      actualMaterialXiCovariant d (actualMaterialRaisedSymbols κ F U Ui d) X q i j) =
      actualMaterialPrescribedHalfTrace (fun x => actualMaterialMissingArray κ F U Ui x d (N x)) h q) :
    let ξ := actualMaterialRaisedTangent κ F U Ui d X
    let V := actualMaterialGeometricDisplacement κ F U Ui d N ξ h
    DifferentiableMaterialTest V q →
    ∀ i j,materialMetricVariation κ F U Ui V (d i) (d j) q=h q i j := by
  intro ξ V hV
  have s := scalar.trans (half_read _ _ _)
  have p := original_actual_material_missing_array_tt_and_symm κ F U Ui q d (N q)
  exact original_smooth_correction_all_ten_of_normal_contraction κ (F:=F) (U:=U) (Ui:=Ui)
    (q:=q) d hF sB N h ξ normal rank hsym hV _ p.1
    (contract_read κ F U Ui q d
      (actualMaterialGeometricNormalCorrection κ F U Ui d N ξ h q)
      (actualMaterialMissingArray κ F U Ui q d (N q))
      (smooth_actual_geometric_normal_trace κ (F:=F) (U:=U) (Ui:=Ui) (q:=q)
      d sB N h ξ rank.self_of_nhds))
    (lift_trace κ F U Ui q d X _ (h q) g p.2 s)

theorem original_smooth_computed_correction_metric_right_inverse
    (κ : ℝ) {F : H→Laboratory} {U Ui : H→M3} {q : H} (d : Fin 4→H)
    (hF : MaterialSmoothFieldAt F U Ui q)
    (sB : ∀ i j,secondForm F U Ui (d i) (d j) q=secondForm F U Ui (d j) (d i) q)
    (N : H→Fin 9→Tangent) (h : H→MaterialSmallMatrix)
    (g : ∀ᶠ x in 𝓝 q,(actualMaterialGramArray κ F U Ui d x).det≠0)
    (normal : ∀ᶠ x in 𝓝 q,∀ a i,targetPair κ (N x a) (targetVelocity F U Ui (d i) x)=0)
    (rank : ∀ᶠ x in 𝓝 q,(actualMaterialNineNormalMatrix κ F U Ui x d (N x)).det≠0)
    (hsym : ∀ i j,h q i j=h q j i) :
    let C := fun x=>actualMaterialMissingArray κ F U Ui x d (N x)
    let Γ := actualMaterialRaisedSymbols κ F U Ui d
    let f := actualMaterialPrescribedHalfTrace C h
    let X := actualMaterialScalarLift d C Γ f
    let V := actualMaterialLocalMetricTest κ F U Ui d N C h
    (∀ i j,DifferentiableAt ℝ (fun x=>C x i j) q) →
    (∀ᶠ x in 𝓝 q,(C x).det≠0) →
    (∀ i,ContDiffAt ℝ ∞ (fun x=>actualMaterialDensityOmega d C Γ x i) q) →
    ContDiffAt ℝ ∞ f q →
    (materialCurlSquare (d 0) (fun i=>d i.succ)
      (fun x=>actualMaterialDensityOmega d C Γ x 0)
      (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) →
    (∀ i,DifferentiableAt ℝ (fun x=>X x i) q) →
    DifferentiableMaterialTest V q →
    ∀ i j,materialMetricVariation κ F U Ui V (d i) (d j) q=h q i j := by
  intro C Γ f X V hC c hΩ hf Hc hX hV
  have sym := (original_actual_material_missing_array_tt_and_symm κ F U Ui q d (N q)).2
  have scalar := original_actual_material_scalar_lift d C Γ f q hC hX hΩ sym c hf Hc
  have eq : V = actualMaterialGeometricDisplacement κ F U Ui d N
      (actualMaterialRaisedTangent κ F U Ui d X) h := by
    unfold V actualMaterialLocalMetricTest
    rfl
  rw [eq] at hV ⊢
  exact finish_rows κ (F:=F) (U:=U) (Ui:=Ui) (q:=q) d hF sB N h g normal rank hsym X scalar hV

#print axioms original_smooth_computed_correction_metric_right_inverse
end SAQG.Sections.Gravity.MaterialGramConnection
