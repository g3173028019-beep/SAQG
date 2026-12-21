import Gravity.Section09ActualScalarJetAlgebra
import Gravity.MaterialFourthJetCurlTransport

/-! The true density Ω and curvature F have the §9 fourth-jet
variation. This differentiates the defining CΩ=−div(C) on a genuinely
invertible neighborhood; the equality is not postulated as data. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialCurl
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem material_local_diff {A : H→ℝ} {q : H} (h : ContDiffAt ℝ ∞ A q) :
    DifferentiableAt ℝ A q := h.differentiableAt (by simp)

def materialPhysicalCurlRow (d : Fin 4→H) (C : H→MaterialSmallMatrix)
    (Γ : MaterialSymbols H) (q : H) : SpatialCurl :=
  fun i=>materialActualCurl (d 0) (d i.succ)
    (fun x=>actualMaterialDensityOmega d C Γ x 0)
    (fun x=>actualMaterialDensityOmega d C Γ x i.succ) q

private theorem actual_omega_pointwise_linear_equation
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    (q : H) (h : (C q).det≠0) :
    C q *ᵥ actualMaterialDensityOmega d C Γ q=
      -actualMaterialArrayDivergence d C Γ q := by
  change C q *ᵥ (-((C q)⁻¹ *ᵥ actualMaterialArrayDivergence d C Γ q))=_
  rw [mulVec_neg,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]

private theorem actual_material_smooth_div (d : Fin 4→H) (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k, ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (A : H→MaterialSmallMatrix) (ha : MaterialSmoothRows A q) (k : Fin 4) :
      ContDiffAt ℝ ∞ (fun x=>actualMaterialArrayDivergence d A Γ x k) q :=
    (ContDiffAt.sum (s:=Finset.univ)
      (fun i _=>original_material_smooth_scalar_partial (ha i k) (d i))).add
      (ContDiffAt.sum (s:=Finset.univ) (fun i _=>
        ContDiffAt.sum (s:=Finset.univ) (fun j _=>(hΓ k i j).mul (ha i j))))

private theorem actual_material_div_deriv (d : Fin 4→H) (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k, ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (A : H→MaterialSmallMatrix) (ha : MaterialSmoothRows A q) (a k : Fin 4) :
      scalarPartial (fun x=>actualMaterialArrayDivergence d A Γ x k) (d a) q =
        (∑ b,scalarPartial (scalarPartial (fun x=>A x b k) (d b)) (d a) q)+
        (∑ i,∑ j,(scalarPartial (fun x=>Γ x k i j) (d a) q*A q i j+
          Γ q k i j*scalarPartial (fun x=>A x i j) (d a) q)) := by
  let F₀ (i : Fin 4) := scalarPartial (fun x=>A x i k) (d i)
  let G₀ (i j : Fin 4) := fun x=>Γ x k i j*A x i j
  let G₁ (i : Fin 4) := fun x=>∑ j,G₀ i j x
  have df i := material_local_diff (original_material_smooth_scalar_partial (ha i k) (d i))
  have df2 (i j : Fin 4) : DifferentiableAt ℝ (G₀ i j) q :=
    (material_local_diff (hΓ k i j)).mul (material_local_diff (ha i j))
  have dF : DifferentiableAt ℝ (fun x=>∑ i,F₀ i x) q :=
    DifferentiableAt.fun_sum (fun i _=>df i)
  have dG (i : Fin 4) : DifferentiableAt ℝ (G₁ i) q :=
    DifferentiableAt.fun_sum (fun j _=>df2 i j)
  have dGsum : DifferentiableAt ℝ (fun x=>∑ i,G₁ i x) q :=
    DifferentiableAt.fun_sum (fun i _=>dG i)
  change scalarPartial (fun x=>(∑ i,F₀ i x)+(∑ i,G₁ i x)) (d a) q=_
  rw [material_actual_partial_add dF dGsum,material_actual_partial_sum (A:=F₀) df,
    material_actual_partial_sum dG]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change scalarPartial (fun x=>∑ j,G₀ i j x) (d a) q=_
  rw [material_actual_partial_sum (df2 i)]
  apply Finset.sum_congr rfl
  intro j _
  exact material_actual_partial_mul (material_local_diff (hΓ k i j))
    (material_local_diff (ha i j)) (d a)

private theorem actual_omega_differentiated_linear_equation
    (d : Fin 4→H) (Γ : MaterialSymbols H) (q : H)
    (hΓ : ∀ i j k, ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (A : H→MaterialSmallMatrix) (ha : MaterialSmoothRows A q) (hn : (A q).det≠0)
      (a k : Fin 4) :
      let Z := actualMaterialDensityOmega d A Γ
      (∑ i,(scalarPartial (fun x=>A x k i) (d a) q*Z q i+
        A q k i*scalarPartial (fun x=>Z x i) (d a) q)) =
        -scalarPartial (fun x=>actualMaterialArrayDivergence d A Γ x k) (d a) q := by
  intro Z
  have HN := ha.det.continuousAt.eventually_ne hn
  have near : (fun x=>(A x *ᵥ Z x) k)=ᶠ[𝓝 q]
    (fun x=>-actualMaterialArrayDivergence d A Γ x k) := by
    filter_upwards [HN] with x hx
    exact congrFun (actual_omega_pointwise_linear_equation d A Γ x hx) k
  have E : scalarPartial (fun x=>(A x *ᵥ Z x) k) (d a) q=
      scalarPartial (fun x=>-actualMaterialArrayDivergence d A Γ x k) (d a) q := by
    unfold scalarPartial
    rw [near.fderiv_eq]
  have zD (i : Fin 4) : DifferentiableAt ℝ (fun x=>Z x i) q :=
    material_local_diff (original_actual_smooth_material_density_Omega d A Γ q ha hn hΓ i)
  let G₀ (i : Fin 4) := fun x=>A x k i*Z x i
  have dg (i : Fin 4) : DifferentiableAt ℝ (G₀ i) q :=
    (material_local_diff (ha k i)).mul (zD i)
  change scalarPartial (fun x=>∑ i,G₀ i x) (d a) q=_ at E
  rw [material_actual_partial_sum dg,
    material_actual_partial_neg (material_local_diff (actual_material_smooth_div d Γ q hΓ A ha k))] at E
  rw [←E]
  apply Finset.sum_congr rfl
  intro i _
  exact (material_actual_partial_mul (material_local_diff (ha k i)) (zD i) (d a)).symm

private theorem actual_divergence_variation_as_second_sum
    (d : Fin 4→H) (C C' : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (q : H)
    (hC : MaterialSmoothRows C q) (hC' : MaterialSmoothRows C' q)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (e : C' q=C q)
    (h1 : ∀ a i j,scalarPartial (fun x=>C' x i j) (d a) q=
      scalarPartial (fun x=>C x i j) (d a) q) (a k : Fin 4) :
    scalarPartial (fun x=>actualMaterialArrayDivergence d C' Γ x k) (d a) q-
    scalarPartial (fun x=>actualMaterialArrayDivergence d C Γ x k) (d a) q =
      ∑ b,(scalarPartial (scalarPartial (fun x=>C' x b k) (d b)) (d a) q-
        scalarPartial (scalarPartial (fun x=>C x b k) (d b)) (d a) q) := by
  let G (A : H→MaterialSmallMatrix) : ℝ :=
    ∑ i,∑ j,(scalarPartial (fun x=>Γ x k i j) (d a) q*A q i j+
      Γ q k i j*scalarPartial (fun x=>A x i j) (d a) q)
  have eg : G C'=G C := by
    unfold G
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [e,h1 a i j]
  have E := actual_material_div_deriv d Γ q hΓ C hC a k
  have E' := actual_material_div_deriv d Γ q hΓ C' hC' a k
  change scalarPartial (fun x=>actualMaterialArrayDivergence d C Γ x k) (d a) q=
    (∑ b,scalarPartial (scalarPartial (fun x=>C x b k) (d b)) (d a) q)+G C at E
  change scalarPartial (fun x=>actualMaterialArrayDivergence d C' Γ x k) (d a) q=
    (∑ b,scalarPartial (scalarPartial (fun x=>C' x b k) (d b)) (d a) q)+G C' at E'
  rw [E,E',eg,Finset.sum_sub_distrib]
  abel

private theorem actual_omega_variation_solve
    (d : Fin 4→H) (C C' : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (q : H)
    (hC : MaterialSmoothRows C q) (hC' : MaterialSmoothRows C' q)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (nd : (C q).det≠0) (e : C' q=C q)
    (h1 : ∀ a i j,scalarPartial (fun x=>C' x i j) (d a) q=
      scalarPartial (fun x=>C x i j) (d a) q) (a : Fin 4) :
    let DW := fun k=>scalarPartial (fun x=>actualMaterialDensityOmega d C' Γ x k) (d a) q-
      scalarPartial (fun x=>actualMaterialDensityOmega d C Γ x k) (d a) q
    let DV := fun k=>scalarPartial (fun x=>actualMaterialArrayDivergence d C' Γ x k) (d a) q-
      scalarPartial (fun x=>actualMaterialArrayDivergence d C Γ x k) (d a) q
    DW= -((C q)⁻¹ *ᵥ DV) := by
  intro DW DV
  let V := actualMaterialArrayDivergence d C Γ
  let V' := actualMaterialArrayDivergence d C' Γ
  let W := actualMaterialDensityOmega d C Γ
  let W' := actualMaterialDensityOmega d C' Γ
  have v0 : V' q=V q := by
    funext k
    change (∑ i,scalarPartial (fun x=>C' x i k) (d i) q)+
      (∑ i,∑ j,Γ q k i j*C' q i j)=_
    simp only [V,actualMaterialArrayDivergence,h1,e]
  have w0 : W' q=W q := by
    funext i
    change -((C' q)⁻¹ *ᵥ V' q) i= -((C q)⁻¹ *ᵥ V q) i
    rw [v0,e]
  have nd' : (C' q).det≠0 := by rwa [e]
  have rel : C q *ᵥ DW= -DV := by
    funext k
    have P := actual_omega_differentiated_linear_equation d Γ q hΓ C' hC' nd' a k
    have Q := actual_omega_differentiated_linear_equation d Γ q hΓ C hC nd a k
    let F := fun i=>scalarPartial (fun x=>C x k i) (d a) q*W q i
    let G := fun i=>C q k i*scalarPartial (fun x=>W x i) (d a) q
    let G' := fun i=>C q k i*scalarPartial (fun x=>W' x i) (d a) q
    have X0 : (∑ i,(F i+G i))= -scalarPartial (fun x=>V x k) (d a) q := Q
    have X1 : (∑ i,(F i+G' i))= -scalarPartial (fun x=>V' x k) (d a) q := by
      change (∑ i,(scalarPartial (fun x=>C' x k i) (d a) q*W' q i+
        C' q k i*scalarPartial (fun x=>W' x i) (d a) q))=
        -scalarPartial (fun x=>V' x k) (d a) q at P
      simpa only [h1,w0,e,F,G'] using P
    change (∑ i,C q k i*(scalarPartial (fun x=>W' x i) (d a) q-
      scalarPartial (fun x=>W x i) (d a) q)) =
      -(scalarPartial (fun x=>V' x k) (d a) q-scalarPartial (fun x=>V x k) (d a) q)
    have E : (∑ i,C q k i*(scalarPartial (fun x=>W' x i) (d a) q-
      scalarPartial (fun x=>W x i) (d a) q))=(∑ i,(G' i-G i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact mul_sub _ _ _
    rw [E,Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib] at X0 X1
    linarith only [X0,X1]
  have P := congrArg (fun v=>(C q)⁻¹ *ᵥ v) rel
  rwa [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nd),one_mulVec,mulVec_neg] at P

theorem original_actual_local_density_curl_second_time_response
    (d : Fin 4→H) (C C' : H→MaterialSmallMatrix) (Γ : MaterialSymbols H)
    (q : H) (hC : MaterialSmoothRows C q) (hC' : MaterialSmoothRows C' q)
    (hΓ : ∀ i j k, ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (nd : (C q).det≠0) (equalC : C' q=C q)
    (first : ∀ a i j,scalarPartial (fun x=>C' x i j) (d a) q=
      scalarPartial (fun x=>C x i j) (d a) q)
    (mixed : ∀ a b, a≠0 ∨ b≠0 → ∀ i j,
      scalarPartial (scalarPartial (fun x=>C' x i j) (d b)) (d a) q=
        scalarPartial (scalarPartial (fun x=>C x i j) (d b)) (d a) q) :
    let δ := fun k=>scalarPartial (scalarPartial (fun x=>C' x 0 k) (d 0)) (d 0) q-
      scalarPartial (scalarPartial (fun x=>C x 0 k) (d 0)) (d 0) q
    materialPhysicalCurlRow d C' Γ q-materialPhysicalCurlRow d C Γ q=
      -projectSpatial ((C q)⁻¹ *ᵥ δ) := by
  intro δ
  let dW (a : Fin 4) (k : Fin 4) :=
    scalarPartial (fun x=>actualMaterialDensityOmega d C' Γ x k) (d a) q-
      scalarPartial (fun x=>actualMaterialDensityOmega d C Γ x k) (d a) q
  let dV (a : Fin 4) (k : Fin 4) :=
    scalarPartial (fun x=>actualMaterialArrayDivergence d C' Γ x k) (d a) q-
      scalarPartial (fun x=>actualMaterialArrayDivergence d C Γ x k) (d a) q
  have split (a k : Fin 4) :
      dV a k=∑ b,(scalarPartial (scalarPartial (fun x=>C' x b k) (d b)) (d a) q-
        scalarPartial (scalarPartial (fun x=>C x b k) (d b)) (d a) q) :=
    actual_divergence_variation_as_second_sum d C C' Γ q hC hC' hΓ equalC first a k
  have dV0 : dV 0=δ := by
    funext k
    rw [split]
    apply Finset.sum_eq_single_of_mem (0:Fin 4) (Finset.mem_univ _)
    intro i _ hi
    exact sub_eq_zero.mpr (mixed 0 i (.inr hi) i k)
  have dVi (i : Fin 3) : dV i.succ=0 := by
    funext k
    rw [split]
    exact Finset.sum_eq_zero (fun j _=>sub_eq_zero.mpr (mixed i.succ j (.inl i.succ_ne_zero) j k))
  have sol (a : Fin 4) : dW a= -((C q)⁻¹ *ᵥ dV a) :=
    actual_omega_variation_solve d C C' Γ q hC hC' hΓ nd equalC first a
  have Z (i : Fin 3) : dW i.succ=0 := by rw [sol,dVi,mulVec_zero,neg_zero]
  funext i
  let a := scalarPartial (fun x=>actualMaterialDensityOmega d C' Γ x i.succ) (d 0) q
  let b := scalarPartial (fun x=>actualMaterialDensityOmega d C' Γ x 0) (d i.succ) q
  let c := scalarPartial (fun x=>actualMaterialDensityOmega d C Γ x i.succ) (d 0) q
  let e := scalarPartial (fun x=>actualMaterialDensityOmega d C Γ x 0) (d i.succ) q
  change (a-b)-(c-e)=_
  calc
    (a-b)-(c-e) = (a-c)-(b-e) := by abel
    _ = dW 0 i.succ-dW i.succ 0 := rfl
    _ = _ := by
      rw [Z,Pi.zero_apply,sub_zero,sol,dV0]
      rfl

#print axioms original_actual_local_density_curl_second_time_response
end
end SAQG.Sections.Gravity.MaterialGramConnection
