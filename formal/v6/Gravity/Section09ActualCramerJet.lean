import Gravity.Section09ActualScalarJetAlgebra
import Gravity.MaterialActualMissingContractionArray

/-! Derivatives of the actual row solution w=−b M⁻¹ at fixed lower
material jets. Invertibility is required only at the reference;
smoothness and the literal cofactor formula yield the near equation. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def materialD₂ (f : H→ℝ) (a b q : H) : ℝ :=
  scalarPartial (scalarPartial f b) a q

private theorem diff₁ {A : H→ℝ} {q : H} (h : ContDiffAt ℝ ∞ A q) :
    DifferentiableAt ℝ A q := h.differentiableAt (by simp)

theorem actual_material_partial_product_second
    {f g : H→ℝ} {q : H} (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g q) (a b : H) :
    materialD₂ (fun x=>f x*g x) a b q =
      materialD₂ f a b q*g q+scalarPartial f b q*scalarPartial g a q+
      (scalarPartial f a q*scalarPartial g b q+f q*materialD₂ g a b q) := by
  have hf' := (hf.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)
  have hg' := (hg.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)
  have h : scalarPartial (fun x=>f x*g x) b =ᶠ[𝓝 q]
    (fun x=>scalarPartial f b x*g x+f x*scalarPartial g b x) := by
    filter_upwards [hf',hg'] with x F G
    exact material_actual_partial_mul (F.differentiableAt (by norm_num))
      (G.differentiableAt (by norm_num)) b
  have df := diff₁ (original_material_smooth_scalar_partial hf b)
  have dg := diff₁ (original_material_smooth_scalar_partial hg b)
  unfold materialD₂
  have E : scalarPartial (scalarPartial (fun x=>f x*g x) b) a q=
      scalarPartial (fun x=>scalarPartial f b x*g x+f x*scalarPartial g b x) a q := by
    change fderiv ℝ (scalarPartial (fun x=>f x*g x) b) q a=
      fderiv ℝ (fun x=>scalarPartial f b x*g x+f x*scalarPartial g b x) q a
    rw [h.fderiv_eq]
  let F := fun x=>scalarPartial f b x*g x
  let G := fun x=>f x*scalarPartial g b x
  have dF : DifferentiableAt ℝ F q := df.mul (diff₁ hg)
  have dG : DifferentiableAt ℝ G q := (diff₁ hf).mul dg
  rw [E,material_actual_partial_add dF dG,material_actual_partial_mul df (diff₁ hg),
    material_actual_partial_mul (diff₁ hf) dg]

private theorem actual_material_second_sum {I : Type*} [Fintype I]
    {f : I→H→ℝ} {q : H} (h : ∀ i,ContDiffAt ℝ ∞ (f i) q) (a b : H) :
    materialD₂ (fun x=>∑ i,f i x) a b q=∑ i,materialD₂ (f i) a b q := by
  have near : ∀ᶠ x in 𝓝 q,∀ i,DifferentiableAt ℝ (f i) x := by
    rw [eventually_all]
    intro i
    filter_upwards [(h i).of_le (show (1:ℕ∞ω)≤∞ by simp) |>.eventually (by simp)] with x h
    exact h.differentiableAt (by norm_num)
  have eq : scalarPartial (fun x=>∑ i,f i x) b =ᶠ[𝓝 q]
      (fun x=>∑ i,scalarPartial (f i) b x) := by
    filter_upwards [near] with x hx
    exact material_actual_partial_sum hx b
  have E : scalarPartial (scalarPartial (fun x=>∑ i,f i x) b) a q =
      scalarPartial (fun x=>∑ i,scalarPartial (f i) b x) a q := by
    change fderiv ℝ (scalarPartial (fun x=>∑ i,f i x) b) q a=
      fderiv ℝ (fun x=>∑ i,scalarPartial (f i) b x) q a
    rw [eq.fderiv_eq]
  unfold materialD₂
  rw [E,material_actual_partial_sum (fun i=>diff₁ (original_material_smooth_scalar_partial (h i) b))]

private theorem actual_material_second_neg {f : H→ℝ} {q : H}
    (h : ContDiffAt ℝ ∞ f q) (a b : H) :
    materialD₂ (fun x=>-f x) a b q= -materialD₂ f a b q := by
  have N : scalarPartial (fun x=>-f x) b=ᶠ[𝓝 q](fun x=>-scalarPartial f b x) := by
    filter_upwards [(h.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)] with x hx
    exact material_actual_partial_neg (hx.differentiableAt (by norm_num)) b
  have R : scalarPartial (scalarPartial (fun x=>-f x) b) a q =
      scalarPartial (fun x=>-scalarPartial f b x) a q := by
    change fderiv ℝ (scalarPartial (fun x=>-f x) b) q a=
      fderiv ℝ (fun x=>-scalarPartial f b x) q a
    rw [N.fderiv_eq]
  unfold materialD₂
  rw [R,material_actual_partial_neg (diff₁ (original_material_smooth_scalar_partial h b))]

def materialCramerWeights {I : Type*} [Fintype I] [DecidableEq I]
    (M : H→Matrix I I ℝ) (b : H→I→ℝ) (q : H) : I→ℝ :=
  -(b q ᵥ* (M q)⁻¹)

private theorem materialCramerWeights_smooth {I : Type*} [Fintype I] [DecidableEq I]
    {M : H→Matrix I I ℝ} {b : H→I→ℝ} {q : H}
    (hM : MaterialSmoothRows M q) (hb : ∀ k,ContDiffAt ℝ ∞ (fun x=>b x k) q)
    (nd : (M q).det≠0) (i : I) :
    ContDiffAt ℝ ∞ (fun x=>materialCramerWeights M b x i) q := by
  unfold materialCramerWeights vecMul dotProduct
  exact (ContDiffAt.sum (s:=Finset.univ) (fun j _=>(hb j).mul ((hM.inv nd) j i))).neg

theorem original_actual_Cramer_matched_lower_jets
    {I : Type*} [Fintype I] [DecidableEq I]
    (M M' : H→Matrix I I ℝ) (b b' : H→I→ℝ) (q : H)
    (hM : MaterialSmoothRows M q) (hM' : MaterialSmoothRows M' q)
    (hb : ∀ k,ContDiffAt ℝ ∞ (fun x=>b x k) q)
    (hb' : ∀ k,ContDiffAt ℝ ∞ (fun x=>b' x k) q) (nd : (M q).det≠0)
    (M0 : M' q=M q) (b0 : b' q=b q)
    (M1 : ∀ (v : H) i j,scalarPartial (fun x=>M' x i j) v q=
      scalarPartial (fun x=>M x i j) v q)
    (b1 : ∀ (v : H) i,scalarPartial (fun x=>b' x i) v q=scalarPartial (fun x=>b x i) v q)
    (a c : H)
    (M2 : ∀ i j,materialD₂ (fun x=>M' x i j) a c q=materialD₂ (fun x=>M x i j) a c q) :
    let w := materialCramerWeights M b
    let w' := materialCramerWeights M' b'
    w' q=w q ∧
    (∀ (v : H) i,scalarPartial (fun x=>w' x i) v q=scalarPartial (fun x=>w x i) v q) ∧
    ((fun i=>materialD₂ (fun x=>w' x i) a c q-materialD₂ (fun x=>w x i) a c q) ᵥ* M q)=
      -(fun i=>materialD₂ (fun x=>b' x i) a c q-materialD₂ (fun x=>b x i) a c q) := by
  intro w w'
  have w0 : w' q=w q := by dsimp [w,w',materialCramerWeights]; rw [M0,b0]
  have nd' : (M' q).det≠0 := by rwa [M0]
  have R (A : H→Matrix I I ℝ) (B : H→I→ℝ) (hA : MaterialSmoothRows A q)
      (dn : (A q).det≠0) (k : I) :
      (fun x=>∑ j,materialCramerWeights A B x j*A x j k)=ᶠ[𝓝 q](fun x=>-B x k) := by
    filter_upwards [hA.det.continuousAt.eventually_ne dn] with x hx
    have E : materialCramerWeights A B x ᵥ* A x= -(B x) := by
      unfold materialCramerWeights
      rw [neg_vecMul,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx),vecMul_one]
    exact congrFun E k
  have D1 (A : H→Matrix I I ℝ) (B : H→I→ℝ) (hA : MaterialSmoothRows A q)
      (hB : ∀ k,ContDiffAt ℝ ∞ (fun x=>B x k) q) (dn : (A q).det≠0) (v : H) (k : I) :
      let W := materialCramerWeights A B
      (∑ j,(scalarPartial (fun x=>W x j) v q*A q j k+W q j*scalarPartial (fun x=>A x j k) v q))
        = -scalarPartial (fun x=>B x k) v q := by
    intro W
    have E : scalarPartial (fun x=>∑ j,W x j*A x j k) v q=
        scalarPartial (fun x=>-B x k) v q := by
      unfold scalarPartial
      rw [(R A B hA dn k).fderiv_eq]
    have ww j : DifferentiableAt ℝ (fun x=>W x j) q :=
      diff₁ (materialCramerWeights_smooth hA hB dn j)
    let P (j : I) := fun x=>W x j*A x j k
    have dP (j : I) : DifferentiableAt ℝ (P j) q := (ww j).mul (diff₁ (hA j k))
    rw [material_actual_partial_sum dP,
      material_actual_partial_neg (diff₁ (hB k))] at E
    rw [←E]
    apply Finset.sum_congr rfl
    intro j _
    exact (material_actual_partial_mul (ww j) (diff₁ (hA j k)) v).symm
  have w1 (v : H) : (fun i=>scalarPartial (fun x=>w' x i) v q)=
      (fun i=>scalarPartial (fun x=>w x i) v q) := by
    apply (Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr nd)))
    funext k
    change (∑ j,(scalarPartial (fun x=>w' x j) v q*M q j k))=
      (∑ j,(scalarPartial (fun x=>w x j) v q*M q j k))
    have P := D1 M' b' hM' hb' nd' v k
    have Q := D1 M b hM hb nd v k
    change (∑ j,(scalarPartial (fun x=>w' x j) v q*M' q j k+
      w' q j*scalarPartial (fun x=>M' x j k) v q)) = -scalarPartial (fun x=>b' x k) v q at P
    change (∑ j,(scalarPartial (fun x=>w x j) v q*M q j k+
      w q j*scalarPartial (fun x=>M x j k) v q)) = -scalarPartial (fun x=>b x k) v q at Q
    simp only [M0,w0,M1,b1,Finset.sum_add_distrib] at P Q
    linarith only [P,Q]
  have D2 (A : H→Matrix I I ℝ) (B : H→I→ℝ) (hA : MaterialSmoothRows A q)
      (hB : ∀ k,ContDiffAt ℝ ∞ (fun x=>B x k) q) (dn : (A q).det≠0) (k : I) :
      let W := materialCramerWeights A B
      (∑ j,(materialD₂ (fun x=>W x j) a c q*A q j k+
        scalarPartial (fun x=>W x j) c q*scalarPartial (fun x=>A x j k) a q+
        (scalarPartial (fun x=>W x j) a q*scalarPartial (fun x=>A x j k) c q+
          W q j*materialD₂ (fun x=>A x j k) a c q)))= -materialD₂ (fun x=>B x k) a c q := by
    intro W
    have R' : (scalarPartial (fun x=>∑ j,W x j*A x j k) c)=ᶠ[𝓝 q]
        scalarPartial (fun x=>-B x k) c :=
      by
        filter_upwards [(R A B hA dn k).fderiv (𝕜:=ℝ)] with x hx
        exact congrArg (fun L : H→L[ℝ]ℝ=>L c) hx
    have E : materialD₂ (fun x=>∑ j,W x j*A x j k) a c q=
        materialD₂ (fun x=>-B x k) a c q := by
      change fderiv ℝ (scalarPartial (fun x=>∑ j,W x j*A x j k) c) q a=
        fderiv ℝ (scalarPartial (fun x=>-B x k) c) q a
      rw [R'.fderiv_eq]
    have ww j : ContDiffAt ℝ ∞ (fun x=>W x j) q := materialCramerWeights_smooth hA hB dn j
    let P (j : I) := fun x=>W x j*A x j k
    have dP (j : I) : ContDiffAt ℝ ∞ (P j) q := (ww j).mul (hA j k)
    rw [actual_material_second_sum dP,actual_material_second_neg (hB k)] at E
    rw [←E]
    apply Finset.sum_congr rfl
    intro j _
    exact (actual_material_partial_product_second (ww j) (hA j k) a c).symm
  refine ⟨w0,fun v i=>congrFun (w1 v) i,?_⟩
  funext k
  have P := D2 M' b' hM' hb' nd' k
  have Q := D2 M b hM hb nd k
  change (∑ j,(materialD₂ (fun x=>w' x j) a c q*M' q j k+
    scalarPartial (fun x=>w' x j) c q*scalarPartial (fun x=>M' x j k) a q+
    (scalarPartial (fun x=>w' x j) a q*scalarPartial (fun x=>M' x j k) c q+
      w' q j*materialD₂ (fun x=>M' x j k) a c q)))= -materialD₂ (fun x=>b' x k) a c q at P
  change (∑ j,(materialD₂ (fun x=>w x j) a c q*M q j k+
    scalarPartial (fun x=>w x j) c q*scalarPartial (fun x=>M x j k) a q+
    (scalarPartial (fun x=>w x j) a q*scalarPartial (fun x=>M x j k) c q+
      w q j*materialD₂ (fun x=>M x j k) a c q)))= -materialD₂ (fun x=>b x k) a c q at Q
  simp only [M0,w0,M1,M2,congrFun (w1 a),congrFun (w1 c),Finset.sum_add_distrib] at P Q
  change (∑ j,(materialD₂ (fun x=>w' x j) a c q-materialD₂ (fun x=>w x j) a c q)*M q j k)
    = -(materialD₂ (fun x=>b' x k) a c q-materialD₂ (fun x=>b x k) a c q)
  simp only [sub_mul,Finset.sum_sub_distrib]
  linarith only [P,Q]

#print axioms actual_material_partial_product_second
#print axioms original_actual_Cramer_matched_lower_jets
end
end SAQG.Sections.Gravity.MaterialGramConnection
