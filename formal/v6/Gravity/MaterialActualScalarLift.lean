import Gravity.MaterialActualDensityContraction

/-! Original §9 formula (lift:inverse): compose the actual C cofactor
with the actual curl current and recover the missing contraction on
the same regular neighborhood. No equality of differential operators
or solved physical history is supplied as an assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open Matrix Set Filter
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMaterialCurlCurrent (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (f : H→ℝ) (q : H) : Fin 4→ℝ :=
  let W := actualMaterialDensityOmega d C Γ
  Fin.cases (materialCurlTemporalCurrent (d 0) (fun i=>d i.succ) (fun x=>W x 0)
    (fun i x=>W x i.succ) f q)
    (fun i=>materialCurlSpatialCurrent (d 0) (fun i=>d i.succ) (fun x=>W x 0)
      (fun i x=>W x i.succ) f i q)

def actualMaterialScalarLift (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (f : H→ℝ) (q : H) : Fin 4→ℝ :=
  actualMaterialLoweredXi C (actualMaterialCurlCurrent d C Γ f) q

theorem original_actual_material_scalar_lift
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    (f : H→ℝ) (q : H)
    (hC : ∀ i j,DifferentiableAt ℝ (fun x=>C x i j) q)
    (hX : ∀ i,DifferentiableAt ℝ (fun x=>actualMaterialScalarLift d C Γ f x i) q)
    (hΩ : ∀ i,ContDiffAt ℝ ∞ (fun x=>actualMaterialDensityOmega d C Γ x i) q)
    (sym : ∀ i j,C q i j=C q j i)
    (hn : ∀ᶠ x in 𝓝 q,(C x).det≠0)
    (hf : ContDiffAt ℝ ∞ f q)
    (hcurl : materialCurlSquare (d 0) (fun i=>d i.succ)
      (fun x=>actualMaterialDensityOmega d C Γ x 0)
      (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) :
    (∑ i,∑ j,C q i j*actualMaterialXiCovariant d Γ
      (actualMaterialScalarLift d C Γ f) q i j)=f q := by
  let Ω := actualMaterialDensityOmega d C Γ
  let W := actualMaterialCurlCurrent d C Γ f
  let X := actualMaterialScalarLift d C Γ f
  have h : ∀ i,(fun x=>(C x *ᵥ X x) i)=ᶠ[𝓝 q](fun x=>W x i) := by
    intro i
    filter_upwards [hn] with x hx
    exact congrFun (original_actual_material_C_raises_the_current C W x hx) i
  have H (i : Fin 4) : materialDensityDerivative (d i) (fun x=>Ω x i)
      (fun x=>(C x *ᵥ X x) i) q=
        materialDensityDerivative (d i) (fun x=>Ω x i) (fun x=>W x i) q := by
    unfold materialDensityDerivative scalarPartial
    exact congrArg₂ (fun (L : H→L[ℝ]ℝ) (r : ℝ)=>L (d i)+Ω q i*r) (h i).fderiv_eq (h i).eq_of_nhds
  rw [original_actual_material_C_density_contraction d C Γ X q hC hX sym hn.self_of_nhds]
  change (∑ i, materialDensityDerivative (d i) (fun x=>Ω x i)
    (fun x=>(C x *ᵥ X x) i) q)=f q
  simp_rw [H]
  rw [Fin.sum_univ_succ]
  exact original_actual_curl_inverse_divergence (d 0) (fun i=>d i.succ)
    (fun x=>Ω x 0) (fun i x=>Ω x i.succ) f q (hΩ 0) (fun i=>hΩ i.succ) hf hcurl

theorem original_actual_material_scalar_lift_support
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (f : H→ℝ)
    (k : Fin 4) : tsupport (fun x=>actualMaterialScalarLift d C Γ f x k)⊆tsupport f := by
  let Ω := actualMaterialDensityOmega d C Γ
  obtain ⟨T,S⟩ := original_actual_curl_inverse_support (d 0) (fun i=>d i.succ)
    (fun x=>Ω x 0) (fun i x=>Ω x i.succ) f
  apply closure_minimal _ (isClosed_tsupport f)
  intro q hq
  by_contra hn
  apply hq
  have Z (i : Fin 4) : actualMaterialCurlCurrent d C Γ f q i=0 := by
    cases i using Fin.cases with
    | zero =>
      change materialCurlTemporalCurrent (d 0) (fun i=>d i.succ)
        (fun x=>Ω x 0) (fun i x=>Ω x i.succ) f q=0
      exact image_eq_zero_of_notMem_tsupport (fun h=>hn (T h))
    | succ j =>
      change materialCurlSpatialCurrent (d 0) (fun i=>d i.succ)
        (fun x=>Ω x 0) (fun i x=>Ω x i.succ) f j q=0
      exact image_eq_zero_of_notMem_tsupport (fun h=>hn (S j h))
  have W0 : actualMaterialCurlCurrent d C Γ f q=0 := funext Z
  change (((C q)⁻¹)*ᵥ(actualMaterialCurlCurrent d C Γ f q)) k=0
  rw [W0,mulVec_zero]
  rfl

#print axioms original_actual_material_scalar_lift
#print axioms original_actual_material_scalar_lift_support
end SAQG.Sections.Gravity.MaterialGramConnection
