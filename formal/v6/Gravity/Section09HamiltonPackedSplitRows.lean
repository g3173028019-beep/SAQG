import Gravity.Section09HamiltonPackedPathGerm
import Gravity.Section09MovingSplitNativeRows

/-! One preweighted interior direction: no exterior variation and no
second multiplication of the source correction. The exact original
packed output derivative is χ·θ times the requested native row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual
attribute [local irreducible] actualHamiltonMetric movingActualMark

private theorem encode_zero_native :
    encodeHamiltonPhysical (0 : MaterialSmallMatrix×ℝ)=0 := by
  funext r
  cases r with
  | none => rfl
  | some i => rfl

/-- The inactive output window uses no regularity of the material
or coordinate chart and no Valid donor. -/
theorem original_packed_zero_window_interior_rows
    (S : RealTorusCinf PackedSectionSlot E) (p : ChartParameters)
    (X₀ ψ₀ : MovingInput→MovingInput) (χ : MovingInput→ℝ) (B : MovingInput→MaterialSmallMatrix×ℝ)
    (x v : E) (q : MovingInput) (zero : χ q=0) (extzero : packedExteriorRead S v q=0) :
    (∀ i j,HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S p X₀ ψ₀ χ B (x+t • v) q).1 i j) 0 0) ∧
      HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S p X₀ ψ₀ χ B (x+t • v) q).2) 0 0 := by
  have E (t : ℝ) : actualPackedExterior S B (x+t • v) q=actualPackedExterior S B x q := by
    have G := original_packed_native_exterior_line S B x v q 0 t (by intro i j; rfl)
      (extzero.trans encode_zero_native.symm)
    simpa only [smul_zero,add_zero] using G
  have P (t : ℝ) : actualPackedHamiltonOutput S p X₀ ψ₀ χ B (x+t • v) q=actualPackedExterior S B x q := by
    simp only [actualPackedHamiltonOutput,filledOutput,zero,zero_smul,zero_add,sub_zero,one_smul,E]
  exact ⟨fun i j=>by simp_rw [P]; exact hasDerivAt_const _ _,
    by simp_rw [P]; exact hasDerivAt_const _ _⟩

/-- The physical metric part of a source-extended split direction.
At a moved point in O use the already verified donor response. At a
moved point outside O, both cut directions vanish on its actual germ;
the equality of chart inverses then forces the requested share to zero. -/
theorem original_zero_extended_Hamilton_split_metric
    (L : Site MovingInput) (coord : L.d=d) (O : Set MovingInput) (A : L.Valid O)
    [DecidablePred (·∈O)] (ψ Φ : MovingInput→MovingInput) (Φc : Continuous Φ)
    (θ : MovingInput→ℝ) (h : MovingInput→MaterialSmallMatrix) (m : MovingInput→ℝ)
    (inside : transportedTargetSupport Φ θ⊆O) (q : MovingInput)
    (hψ : DifferentiableAt ℝ ψ q) (hΦ : DifferentiableAt ℝ Φ (ψ q))
    (plane : RespectsMaterialCoordinatePlane ψ d e q) (inverse : Φ ∘ ψ =ᶠ[𝓝 q] id)
    (metric : ∀ y∈O,MaterialSmoothRows (actualMaterialTensorPullback Φ d e (targetMetricShare θ h)) y)
    (mark : ∀ y∈O,ContDiffAt ℝ ∞ (targetMarkShare θ m) y)
    (sym : ∀ i j,actualMaterialTensorPullback Φ d e (targetMetricShare θ h) (ψ q) i j =
      actualMaterialTensorPullback Φ d e (targetMetricShare θ h) (ψ q) j i)
    (i j : Fin 4) :
    let u := actualMaterialTensorPullback Φ d e (targetMetricShare θ h)
    let v := targetMarkShare θ m
    let W := extendCorrectionByZero O (L.correction u v)
    let ξ := extendCorrectionByZero O (L.shift u v)
    HasDerivAt (fun t : ℝ=>(actualHamiltonPhysicalOutput L.p (fullHamiltonMaterialLine L.X W t)
      (materialAxialRetreat d ξ t ∘ ψ) q).1 i j) (targetMetricShare θ h q i j) 0 := by
  intro u v W ξ
  by_cases H : ψ q∈O
  · have E := original_native_Hamilton_moved_metric_line_germ L.p L.X ψ W (L.correction u v) ξ
      (L.shift u v) q hψ.continuousAt
      (original_extension_by_zero_on_active_germ O A.1 _ H)
      (original_extension_by_zero_on_active_germ O A.1 _ H)
    have K := Moving9.Site.original_moving_valid_donor_Hamilton_path_germ L coord O A ψ Φ
      (fun _=>1) (fun _=>0) (targetMetricShare θ h) (fun _=>0) v q
      (fun _=>hψ) (fun _=>plane) metric mark (fun _=>H)
    have P := A.pulled_metric ψ Φ e (by simpa only [coord] using original_material_spacetime_frame_dual)
      hψ hΦ (by simpa only [coord] using plane) inverse (targetMetricShare θ h)
      (by simpa only [coord] using metric) mark H (by simpa only [coord] using sym) i j
    have K₁ := K.mono (fun _ H₁=>congrArg (fun A : MaterialSmallMatrix×ℝ=>A.1 i j) H₁)
    simp only [fullHamiltonFilledLine,Moving9.Site.filledMovingResponse,filledOutput,one_smul,sub_self,
      zero_smul,add_zero] at K₁
    have D : HasDerivAt (fun t : ℝ=>(actualHamiltonPhysicalOutput L.p
        (fullHamiltonMaterialLine L.X (L.correction u v) t)
        (materialAxialRetreat d (L.shift u v) t ∘ ψ) q).1 i j)
        (targetMetricShare θ h q i j) 0 := P.congr_of_eventuallyEq K₁
    exact D.congr_of_eventuallyEq
      (E.mono (fun _ E₁=>congrArg (fun G : MaterialSmallMatrix=>G i j) E₁))
  · have outside : ψ q∉transportedTargetSupport Φ θ := fun z=>H (inside z)
    obtain ⟨Z,T⟩ := A.original_split_correction_zero_off_transported_support Φ Φc e θ h m outside
    rw [coord] at Z T
    have E := original_native_Hamilton_moved_metric_line_germ L.p L.X ψ W 0 ξ 0 q
      hψ.continuousAt Z T
    have θ0 : θ q=0 := by
      apply Function.notMem_support.mp
      intro U
      have V : Φ (ψ q)=q := inverse.eq_of_nhds
      exact outside (Or.inl (show Φ (ψ q)∈tsupport θ from V.symm ▸ subset_tsupport _ U))
    have T₀ : HasDerivAt (fun t : ℝ=>(actualHamiltonPhysicalOutput L.p
        (fullHamiltonMaterialLine L.X 0 t) (materialAxialRetreat d 0 t ∘ ψ) q).1 i j) 0 0 := by
      have X (t : ℝ) : fullHamiltonMaterialLine L.X 0 t=L.X := by
        funext y
        simp [fullHamiltonMaterialLine]
      have Y (t : ℝ) : materialAxialRetreat d 0 t ∘ ψ=ψ := by
        funext y
        simp [Function.comp_apply,materialAxialRetreat,materialAxialVelocity]
      simp_rw [X,Y]
      exact hasDerivAt_const _ _
    rw [show targetMetricShare θ h q i j=0 by simp [targetMetricShare,θ0]]
    exact T₀.congr_of_eventuallyEq (E.mono (fun _ E₁=>congrArg (fun G : MaterialSmallMatrix=>G i j) E₁))

theorem original_packed_actual_split_interior_rows
    (S : RealTorusCinf PackedSectionSlot E)
    (L : Site MovingInput) (coord : L.d=d) (O : Set MovingInput) (A : L.Valid O) [DecidablePred (·∈O)]
    (Xref ψref Φ : MovingInput→MovingInput) (Φc : Continuous Φ) (χ θ : MovingInput→ℝ)
    (B : MovingInput→MaterialSmallMatrix×ℝ) (h : MovingInput→MaterialSmallMatrix)
    (m : MovingInput→ℝ) (x v : E) (q : MovingInput)
    (inside : transportedTargetSupport Φ θ⊆O) :
    let ψ := actualPackedCoordinates S ψref x
    let u := actualMaterialTensorPullback Φ d e (targetMetricShare θ h)
    let W := extendCorrectionByZero O (L.correction u (targetMarkShare θ m))
    let ξ := extendCorrectionByZero O (L.shift u (targetMarkShare θ m))
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝 q] L.X) →
    (χ q≠0 → actualPackedImmersion S Xref x =ᶠ[𝓝 (ψ q)] L.X) →
    (χ q≠0 → ∀ᶠ y in 𝓝 q,packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝 (ψ q),packedMaterialRead S v y=packedMaterialTangent (packedNativeIndex y) (W y)) →
    (χ q≠0 → ∀ᶠ y in 𝓝 q,packedAxialRead S v y=packedAxialLinear (ξ (ψ y))) →
    packedExteriorRead S v q=0 →
    (χ q≠0→DifferentiableAt ℝ ψ q) →
    (χ q≠0→DifferentiableAt ℝ Φ (ψ q)) →
    (χ q≠0→RespectsMaterialCoordinatePlane ψ d e q) →
    (χ q≠0→Φ ∘ ψ =ᶠ[𝓝 q] id) →
    (∀ y∈O,MaterialSmoothRows u y) →
    (∀ y∈O,ContDiffAt ℝ ∞ (targetMarkShare θ m) y) →
    (χ q≠0→∀ i j,u (ψ q) i j=u (ψ q) j i) →
    (∀ i j,HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S L.p Xref ψref χ B (x+t • v) q).1 i j)
       (χ q*θ q*h q i j) 0) ∧
      HasDerivAt (fun t : ℝ=>(actualPackedHamiltonOutput S L.p Xref ψref χ B (x+t • v) q).2)
        (χ q*θ q*m q) 0 := by
  intro ψ u W ξ bx bx' w w' ax ext hψ hΦ plane inv metric mark sym
  by_cases z : χ q=0
  · simpa only [z,zero_mul] using original_packed_zero_window_interior_rows S L.p Xref ψref χ B x v q z ext
  have P := original_packed_actual_filled_line_germ S L.p Xref ψref L.X W χ B ξ
    (0 : MovingInput→MaterialSmallMatrix) (0 : MovingInput→ℝ) x v q
    bx bx' w w' ax (ext.trans encode_zero_native.symm) (by intro i j; rfl)
  have markRows := (A.original_target_split_zero_extended_native_rows ψ Φ Φc e θ h m inside q
    (by simpa only [coord] using original_material_spacetime_frame_dual)
    (hψ z) (hΦ z) (by simpa only [coord] using plane z) (inv z)
    (by simpa only [coord] using metric) mark (by simpa only [coord] using sym z)).2
  have M : HasDerivAt (fun t : ℝ=>actualHamiltonMark L.p (fullHamiltonMaterialLine L.X W t) q)
      (targetMarkShare θ m q) 0 := by
    have G : (fun t : ℝ=>actualHamiltonMark L.p (fullHamiltonMaterialLine L.X W t) q) =
        (fun t : ℝ=>Moving9.Site.actualResponsePathMark L.p L.X W L.d t q) := by
      funext t
      unfold actualHamiltonMark Moving9.Site.actualResponsePathMark actualMovingMarkJet
      rw [coord]
      rfl
    rw [G]
    simpa only [coord,W,u] using markRows
  constructor
  · intro i j
    have G := original_zero_extended_Hamilton_split_metric L coord O A ψ Φ Φc θ h m inside q
      (hψ z) (hΦ z) (plane z) (inv z) metric mark (sym z) i j
    apply HasDerivAt.congr_of_eventuallyEq ?_ (P.mono fun _ E=>congrArg (fun a : MaterialSmallMatrix×ℝ=>a.1 i j) E)
    change HasDerivAt (fun t : ℝ=>χ q*
      (actualHamiltonPhysicalOutput L.p (fullHamiltonMaterialLine L.X W t)
        (materialAxialRetreat d ξ t ∘ ψ) q).1 i j+
      (1-χ q)*((actualPackedExterior S B x q).1 i j+t*0)) (χ q*θ q*h q i j) 0
    simp only [mul_zero,add_zero]
    simpa only [targetMetricShare,Matrix.smul_apply,smul_eq_mul,mul_assoc] using
      (G.const_mul (χ q)).add_const ((1-χ q)*(actualPackedExterior S B x q).1 i j)
  · apply HasDerivAt.congr_of_eventuallyEq ?_ (P.mono fun _ E=>congrArg Prod.snd E)
    change HasDerivAt (fun t : ℝ=>χ q*actualHamiltonMark L.p (fullHamiltonMaterialLine L.X W t) q+
      (1-χ q)*((actualPackedExterior S B x q).2+t*0)) (χ q*θ q*m q) 0
    simp only [mul_zero,add_zero]
    simpa only [targetMarkShare,mul_assoc] using
      (M.const_mul (χ q)).add_const ((1-χ q)*(actualPackedExterior S B x q).2)

#print axioms original_packed_zero_window_interior_rows
#print axioms original_zero_extended_Hamilton_split_metric
#print axioms original_packed_actual_split_interior_rows
end SAQG.Sections.Gravity.Hamilton09
