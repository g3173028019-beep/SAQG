import Gravity.Section09ForwardResidual

/-! Newton residual on the auxiliary spacetime torus. Transport the metric
window with the actual forward chart. Its product-rule term is necessary:
holding the metric window fixed would leave the internal defect uncontrolled
by the blended one. The mark still uses its fixed native window. -/
noncomputable section
set_option autoImplicit false
open Set Filter Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def nativeTransportedBlend (θ : H→ℝ) (g b : H→MaterialSmallMatrix) (x : H) :
    MaterialSmallMatrix := Matrix.of (fun i j=>θ x*g x i j+(1-θ x)*b x i j)

def nativeAxialScalar (θ : H→ℝ) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) : ℝ :=
  fderiv ℝ θ q (materialAxialVelocity d ξ q)

theorem original_transported_window_derivative
    (φ : H→H) (χ : H→ℝ) (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H)
    (hs : DifferentiableAt ℝ (χ ∘ φ) q) :
    HasDerivAt (fun t=>χ (φ (materialAxialAdvance d ξ t q)))
      (nativeAxialScalar (χ∘φ) d ξ q) 0 := by
  have A : HasDerivAt (fun t=>materialAxialAdvance d ξ t q) (materialAxialVelocity d ξ q) 0 := by
    simpa [materialAxialAdvance,materialAxialRetreat] using
      ((hasDerivAt_id (0:ℝ)).smul_const (materialAxialVelocity d ξ q)).const_add q
  exact hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 A (by simp [materialAxialAdvance,materialAxialRetreat])

private theorem native_axial_scalar_sum (θ : H→ℝ) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) :
    nativeAxialScalar θ d ξ q = ∑ k,ξ q k*fderiv ℝ θ q (d k) := by
  simp [nativeAxialScalar,materialAxialVelocity,map_sum,map_smul,smul_eq_mul]

theorem original_native_lie_transported_blend
    (θ : H→ℝ) (g b : H→MaterialSmallMatrix) (d : Fin 4→H)
    (ξ : H→Fin 4→ℝ) (q : H) (i j : Fin 4)
    (hs : DifferentiableAt ℝ θ q)
    (hg : DifferentiableAt ℝ (fun x=>g x i j) q)
    (hb : DifferentiableAt ℝ (fun x=>b x i j) q) :
    materialNativeLie (nativeTransportedBlend θ g b) d ξ q i j =
      θ q * materialNativeLie g d ξ q i j +
      (1-θ q)*materialNativeLie b d ξ q i j +
      nativeAxialScalar θ d ξ q*(g q i j-b q i j) := by
  have J (k : Fin 4) :
      fderiv ℝ (fun x=>θ x*g x i j+(1-θ x)*b x i j) q (d k) =
        θ q*fderiv ℝ (fun x=>g x i j) q (d k) +
        (1-θ q)*fderiv ℝ (fun x=>b x i j) q (d k) +
        fderiv ℝ θ q (d k)*(g q i j-b q i j) := by
    have HH := (hs.hasFDerivAt.fun_mul hg.hasFDerivAt).fun_add
      ((hs.hasFDerivAt.const_sub 1).fun_mul hb.hasFDerivAt)
    rw [HH.fderiv]
    simp
    ring
  unfold materialNativeLie
  rw [native_axial_scalar_sum]
  simp only [nativeTransportedBlend, Matrix.of_apply]
  simp_rw [J]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem original_transported_blend_derivative
    (G B : ℝ→H→MaterialSmallMatrix) (φ : H→H) (χ : H→ℝ)
    (d : Fin 4→H) (ξ : H→Fin 4→ℝ) (q : H) (i j : Fin 4) (u : ℝ)
    (hs : DifferentiableAt ℝ (χ∘φ) q)
    (hg : DifferentiableAt ℝ (fun x=>G 0 x i j) q)
    (hb : DifferentiableAt ℝ (fun x=>B 0 x i j) q)
    (dG : HasDerivAt (fun t=>G t q i j) (u+materialNativeLie (G 0) d ξ q i j) 0)
    (dB : HasDerivAt (fun t=>B t q i j) (u+materialNativeLie (B 0) d ξ q i j) 0) :
    HasDerivAt (fun t=>nativeTransportedBlend (χ∘φ∘materialAxialAdvance d ξ t) (G t) (B t) q i j)
      (u+materialNativeLie (nativeTransportedBlend (χ∘φ) (G 0) (B 0)) d ξ q i j) 0 := by
  let θ := χ∘φ
  have C := original_transported_window_derivative φ χ d ξ q hs
  have C0 : χ (φ (materialAxialAdvance d ξ 0 q)) = θ q := by
    simp [θ,materialAxialAdvance,materialAxialRetreat]
  have U := (C.fun_mul dG).add ((C.const_sub 1).fun_mul dB)
  rw [original_native_lie_transported_blend θ (G 0) (B 0) d ξ q i j hs hg hb]
  convert U using 1
  · rfl
  · rw [C0]
    ring

/-- The reached residual is the complete blended residual. At interior
points where both windows are 1, these equations are the original metric
and mark equations, not a division by a small cutoff. -/
theorem original_transported_blend_full_residual
    (G B : ℝ→H→MaterialSmallMatrix) (φ : H→H) (χ : H→ℝ) (h : H→MaterialSmallMatrix)
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (ξ : H→Fin 4→ℝ)
    (q : H) (i j : Fin 4) (u : ℝ)
    (hd : ∀ a b,e a (d b)=if a=b then 1 else 0)
    (hx : ∀ a,DifferentiableAt ℝ (fun x=>ξ x a) q)
    (hφ : ∀ᶠ t in 𝓝 (0:ℝ),DifferentiableAt ℝ φ (materialAxialAdvance d ξ t q))
    (hP : ∀ a b,DifferentiableAt ℝ (fun x=>actualMaterialTensorPullback φ d e h x a b) q)
    (hs : DifferentiableAt ℝ (χ∘φ) q)
    (hg : DifferentiableAt ℝ (fun x=>G 0 x i j) q)
    (hb : DifferentiableAt ℝ (fun x=>B 0 x i j) q)
    (dG : HasDerivAt (fun t=>G t q i j) (u+materialNativeLie (G 0) d ξ q i j) 0)
    (dB : HasDerivAt (fun t=>B t q i j) (u+materialNativeLie (B 0) d ξ q i j) 0) :
    HasDerivAt (fun t=>nativeTransportedBlend (χ∘φ∘materialAxialAdvance d ξ t) (G t) (B t) q i j -
      actualMaterialTensorPullback (φ∘materialAxialAdvance d ξ t) d e h q i j)
      (u+materialNativeLie (fun x=>nativeTransportedBlend (χ∘φ) (G 0) (B 0) x -
        actualMaterialTensorPullback φ d e h x) d ξ q i j) 0 := by
  let b0 := nativeTransportedBlend (χ∘φ) (G 0) (B 0)
  have bd : DifferentiableAt ℝ (fun x=>b0 x i j) q :=
    (hs.mul hg).add ((hs.const_sub 1).mul hb)
  have C := original_transported_blend_derivative G B φ χ d ξ q i j u hs hg hb dG dB
  have F := original_actual_forward_target_pullback_derivative φ d e h ξ q i j hd hx hφ hP
  -- No assumption about unrelated matrix components is needed by this row.
  have LieD :
      materialNativeLie (fun x=>b0 x-actualMaterialTensorPullback φ d e h x) d ξ q i j =
      materialNativeLie b0 d ξ q i j-materialNativeLie (actualMaterialTensorPullback φ d e h) d ξ q i j := by
    unfold materialNativeLie
    have K := (bd.hasFDerivAt.sub (hP i j).hasFDerivAt).fderiv
    change fderiv ℝ (fun x=>b0 x i j-actualMaterialTensorPullback φ d e h x i j) q =
      fderiv ℝ (fun x=>b0 x i j) q-fderiv ℝ (fun x=>actualMaterialTensorPullback φ d e h x i j) q at K
    simp [Matrix.sub_apply,K,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [LieD]
  convert C.sub F using 1; ring

theorem original_fixed_mark_window_derivative
    (M B : ℝ→ℝ) (χ v : ℝ)
    (dM : HasDerivAt M v 0) (dB : HasDerivAt B v 0) :
    HasDerivAt (fun t=>χ*M t+(1-χ)*B t) v 0 := by
  convert (dM.const_mul χ).fun_add (dB.const_mul (1-χ)) using 1; ring

/-- On the smaller tube the transported metric window and the true native
mark window both equal one. Vanishing of the two actual blended residuals
there supplies the intended equations regardless of the exterior data. -/
theorem original_transported_blend_readback_interior
    (g b h : H→MaterialSmallMatrix) (φ : H→H) (χ χmark : H→ℝ)
    (M exteriorM targetM : H→ℝ)
    (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H)
    (c : χ (φ q)=1) (cm : χmark q=1)
    (Eg : nativeTransportedBlend (χ∘φ) g b q-actualMaterialTensorPullback φ d e h q=0)
    (Em : χmark q*M q+(1-χmark q)*exteriorM q-targetM q=0) :
    g q=actualMaterialTensorPullback φ d e h q ∧ M q=targetM q := by
  have I : nativeTransportedBlend (χ∘φ) g b q=g q := by
    ext i j
    simp [nativeTransportedBlend,c]
  rw [I] at Eg
  refine ⟨sub_eq_zero.mp Eg, ?_⟩
  simpa [cm,sub_eq_zero] using Em

#print axioms original_transported_window_derivative
#print axioms original_native_lie_transported_blend
#print axioms original_transported_blend_derivative
#print axioms original_transported_blend_full_residual
#print axioms original_fixed_mark_window_derivative
#print axioms original_transported_blend_readback_interior
end SAQG.Sections.Gravity.MaterialGramConnection
