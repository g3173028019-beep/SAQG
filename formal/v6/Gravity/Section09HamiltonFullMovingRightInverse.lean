import Gravity.Section09HamiltonForwardPair
import Gravity.Section09ActualCorrectionMovingMark

/-! Pointwise right-inverse readback of the original Hamilton map at a
full moving history. The true P/Q mark control and actual axial retreat
are on the same line. The metric input is the exact fixed-site moving
material derivative before the retreat; no target-dependent map is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Matrix
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.Hamilton09
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

def fullHamiltonMarkForcing (p : ChartParameters) (X Y₀ : MovingInput→MovingInput)
    (m : MovingInput→ℝ) (q : MovingInput) : ℝ :=
  m q-actualMovingMarkResponse p X Y₀ (d 3) q

def fullHamiltonAxialVelocity (p : ChartParameters) (X Y₀ : MovingInput→MovingInput)
    (m : MovingInput→ℝ) (q : MovingInput) (i : Fin 4) : ℝ :=
  actualMovingMarkAxialFactor p X d q i*fullHamiltonMarkForcing p X Y₀ m q

def fullHamiltonMaterialCorrection (p : ChartParameters) (X Y₀ : MovingInput→MovingInput)
    (m : MovingInput→ℝ) (q : MovingInput) : MovingInput :=
  Y₀ q+fderiv ℝ X q (materialAxialVelocity d (fullHamiltonAxialVelocity p X Y₀ m) q)

def fullHamiltonMaterialLine (X W : MovingInput→MovingInput) (t : ℝ) (q : MovingInput) : MovingInput :=
  X q+t • W q

def fullHamiltonMetricLine (p : ChartParameters) (X W : MovingInput→MovingInput)
    (q : ℝ×MovingInput) : MaterialSmallMatrix :=
  actualHamiltonMetric p (fullHamiltonMaterialLine X W q.1) q.2

def fullHamiltonFilledLine (p : ChartParameters) (X ψ W : MovingInput→MovingInput)
    (ξ : MovingInput→Fin 4→ℝ) (χ : MovingInput→ℝ)
    (B h : MovingInput→MaterialSmallMatrix) (C m : MovingInput→ℝ) (t : ℝ) (q : MovingInput) :
    MaterialSmallMatrix×ℝ :=
  filledOutput χ (actualHamiltonPhysicalOutput p (fullHamiltonMaterialLine X W t)
    (materialAxialRetreat d ξ t ∘ ψ)) (fun x=>(B x+t • h x,C x+t*m x)) q

theorem original_Hamilton_full_moving_mark_control
    (p : ChartParameters) (X Y₀ : MovingInput→MovingInput) (m : MovingInput→ℝ) (q : MovingInput)
    (hX : DifferentiableAt ℝ X q) (hY : DifferentiableAt ℝ Y₀ q)
    (hM : DifferentiableAt ℝ (movingActualMark p) (actualMovingMarkJet X (d 3) q))
    (rank : ∀ᶠ x in 𝓝 q,actualMovingMarkAxialDet p X d x≠0)
    (hP : DifferentiableAt ℝ (actualMovingMarkP p X (d 3)) q)
    (hAx : DifferentiableAt ℝ
      (actualMovingMarkAxialDisplacement p X d (fullHamiltonMarkForcing p X Y₀ m)) q) :
    HasDerivAt (fun t=>actualHamiltonMark p
      (fullHamiltonMaterialLine X (fullHamiltonMaterialCorrection p X Y₀ m) t) q) (m q) 0 := by
  let w := fullHamiltonMarkForcing p X Y₀ m
  let Z := actualMovingMarkAxialDisplacement p X d w
  have EW : fullHamiltonMaterialCorrection p X Y₀ m=fun x=>Y₀ x+Z x := by
    funext x
    exact congrArg (Y₀ x+·) (original_moving_native_axial_is_tangent p X d w x).symm
  rw [EW]
  have A := original_moving_native_mark_has_literal_derivative p X (fun x=>Y₀ x+Z x) (d 3) q
    hX (hY.fun_add hAx) hM
  have R := original_moving_native_axial_mark_response p X d w q rank hP hAx
  have E : actualMovingMarkResponse p X (fun x=>Y₀ x+Z x) (d 3) q=m q := by
    unfold actualMovingMarkResponse at R ⊢
    rw [fderiv_fun_add hY hAx]
    simp only [add_apply,map_add]
    have C : actualMovingMarkS p X (d 3) q (Y₀ q) +
        actualMovingMarkP p X (d 3) q (fderiv ℝ Y₀ q (d 3)) + w q=m q := by
      unfold w fullHamiltonMarkForcing actualMovingMarkResponse
      ring
    linarith only [R,C]
  exact E ▸ A

theorem original_Hamilton_full_moving_metric_retreat_control
    (p : ChartParameters) (X ψ Φ W : MovingInput→MovingInput) (h : MovingInput→MaterialSmallMatrix)
    (ξ : MovingInput→Fin 4→ℝ) (q : MovingInput) (i j : Fin 4)
    (hψ : DifferentiableAt ℝ ψ q) (hΦ : DifferentiableAt ℝ Φ (ψ q))
    (plane : RespectsMaterialCoordinatePlane ψ d e q) (inverse : Φ ∘ ψ =ᶠ[𝓝 q] id)
    (hξ : ∀ k,DifferentiableAt ℝ (fun x=>ξ x k) (ψ q))
    (hG : ∀ a b,DifferentiableAt ℝ (fun z=>fullHamiltonMetricLine p X W z a b) (0,ψ q))
    (fixedSite : ∀ a b,HasDerivAt (fun t=>fullHamiltonMetricLine p X W (t,ψ q) a b)
      ((actualMaterialTensorPullback Φ d e h (ψ q)) a b+
        materialNativeLie (actualHamiltonMetric p X) d ξ (ψ q) a b) 0) :
    HasDerivAt (fun t=>(actualHamiltonPhysicalOutput p (fullHamiltonMaterialLine X W t)
      (materialAxialRetreat d ξ t ∘ ψ) q).1 i j) (h q i j) 0 := by
  let G := fullHamiltonMetricLine p X W
  let R := fun x=>Matrix.of fun a b=>
    (actualMaterialTensorPullback Φ d e h x) a b+
      materialNativeLie (actualHamiltonMetric p X) d ξ x a b
  have H : (fun x=>G (0,x))=actualHamiltonMetric p X := by
    have Y : fullHamiltonMaterialLine X W 0=X := by
      funext x
      simp [fullHamiltonMaterialLine]
    funext x
    change actualHamiltonMetric p (fullHamiltonMaterialLine X W 0) x=_
    rw [Y]
  have D := original_actual_material_retreat_pullback_along_axial_map G R ψ d e ξ q i j
    original_material_spacetime_frame_dual hψ plane hξ hG fixedSite
  have J : (fun x=>Matrix.of fun a b=>R x a b-materialNativeLie (fun y=>G (0,y)) d ξ x a b)=
      actualMaterialTensorPullback Φ d e h := by
    funext x
    ext a b
    simp [R,H]
  rw [J,original_actual_material_inverse_pullbacks ψ Φ d e h q
    original_material_spacetime_frame_dual hψ hΦ plane inverse] at D
  exact D

/-- Exactly the derivative of the filled map, with no collar conditions
where its existing fixed window is zero. -/
theorem original_Hamilton_full_moving_filled_line_rows
    (p : ChartParameters) (X ψ W : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ)
    (χ : MovingInput→ℝ) (B h : MovingInput→MaterialSmallMatrix) (C m : MovingInput→ℝ)
    (q : MovingInput)
    (G : χ q≠0 → ∀ i j,HasDerivAt
      (fun t=>(actualHamiltonPhysicalOutput p (fullHamiltonMaterialLine X W t)
        (materialAxialRetreat d ξ t ∘ ψ) q).1 i j) (h q i j) 0)
    (M : χ q≠0 → HasDerivAt (fun t=>actualHamiltonMark p (fullHamiltonMaterialLine X W t) q) (m q) 0) :
    (∀ i j,HasDerivAt (fun t=>(fullHamiltonFilledLine p X ψ W ξ χ B h C m t q).1 i j) (h q i j) 0) ∧
    HasDerivAt (fun t=>(fullHamiltonFilledLine p X ψ W ξ χ B h C m t q).2) (m q) 0 := by
  have E (z v : ℝ) : HasDerivAt (fun t=>z+t*v) v 0 := by
    simpa only [one_mul,id_eq] using (((hasDerivAt_id (0:ℝ)).mul_const v).const_add z)
  by_cases o : χ q=0
  · constructor
    · intro i j
      simpa [fullHamiltonFilledLine,filledOutput,o,smul_eq_mul] using E (B q i j) (h q i j)
    · simpa [fullHamiltonFilledLine,filledOutput,o,smul_eq_mul] using E (C q) (m q)
  · constructor
    · intro i j
      have A := ((G o i j).const_mul (χ q)).fun_add ((E (B q i j) (h q i j)).const_mul (1-χ q))
      have w : χ q*h q i j+(1-χ q)*h q i j=h q i j := by ring
      have Q (t : ℝ) : (fullHamiltonFilledLine p X ψ W ξ χ B h C m t q).1 i j =
          χ q*(actualHamiltonPhysicalOutput p (fullHamiltonMaterialLine X W t)
            (materialAxialRetreat d ξ t ∘ ψ) q).1 i j +
            (1-χ q)*(B q i j+t*h q i j) := rfl
      simp_rw [Q]
      rwa [w] at A
    · have A := ((M o).const_mul (χ q)).fun_add ((E (C q) (m q)).const_mul (1-χ q))
      have w : χ q*m q+(1-χ q)*m q=m q := by ring
      simpa only [fullHamiltonFilledLine,filledOutput,actualHamiltonPhysicalOutput,Prod.smul_mk,
        Prod.mk_add_mk,smul_eq_mul,w] using A

/-- The actual full material and coordinate velocities of the source
give the prescribed rows of the literal filled map. The only physical
metric input is its genuine fixed-site derivative (before retreat). -/
theorem original_Hamilton_full_moving_correction_reads_prescribed_rows
    (p : ChartParameters) (X Y₀ ψ Φ : MovingInput→MovingInput)
    (χ : MovingInput→ℝ) (B h : MovingInput→MaterialSmallMatrix) (C m : MovingInput→ℝ)
    (q : MovingInput) :
    let ξ := fullHamiltonAxialVelocity p X Y₀ m
    let W := fullHamiltonMaterialCorrection p X Y₀ m
    (χ q≠0 → DifferentiableAt ℝ ψ q ∧ DifferentiableAt ℝ Φ (ψ q) ∧
      RespectsMaterialCoordinatePlane ψ d e q ∧ (Φ ∘ ψ =ᶠ[𝓝 q] id) ∧
      (∀ k,DifferentiableAt ℝ (fun x=>ξ x k) (ψ q)) ∧
      (∀ a b,DifferentiableAt ℝ (fun z=>fullHamiltonMetricLine p X W z a b) (0,ψ q)) ∧
      (∀ a b,HasDerivAt (fun t=>fullHamiltonMetricLine p X W (t,ψ q) a b)
        ((actualMaterialTensorPullback Φ d e h (ψ q)) a b+
          materialNativeLie (actualHamiltonMetric p X) d ξ (ψ q) a b) 0)) →
    (χ q≠0 → DifferentiableAt ℝ X q ∧ DifferentiableAt ℝ Y₀ q ∧
      DifferentiableAt ℝ (movingActualMark p) (actualMovingMarkJet X (d 3) q) ∧
      (∀ᶠ x in 𝓝 q,actualMovingMarkAxialDet p X d x≠0) ∧
      DifferentiableAt ℝ (actualMovingMarkP p X (d 3)) q ∧
      DifferentiableAt ℝ
        (actualMovingMarkAxialDisplacement p X d (fullHamiltonMarkForcing p X Y₀ m)) q) →
    (∀ i j,HasDerivAt (fun t=>(fullHamiltonFilledLine p X ψ W ξ χ B h C m t q).1 i j) (h q i j) 0) ∧
    HasDerivAt (fun t=>(fullHamiltonFilledLine p X ψ W ξ χ B h C m t q).2) (m q) 0 ∧
    HasDerivAt (fun t=>(materialAxialRetreat d ξ t ∘ ψ) q) (-materialAxialVelocity d ξ (ψ q)) 0 := by
  intro ξ W G M
  have A := original_Hamilton_full_moving_filled_line_rows p X ψ W ξ χ B h C m q
    (fun o i j=>by
      obtain ⟨a,b,c,inv,f,g,hg⟩ := G o
      exact original_Hamilton_full_moving_metric_retreat_control p X ψ Φ W h ξ q i j a b c inv f g hg)
    (fun o=>by
      obtain ⟨x,y,j,r,s,a⟩ := M o
      exact original_Hamilton_full_moving_mark_control p X Y₀ m q x y j r s a)
  exact ⟨A.1,A.2,original_actual_material_axial_coordinate_velocity ψ d ξ q⟩

#print axioms original_Hamilton_full_moving_mark_control
#print axioms original_Hamilton_full_moving_metric_retreat_control
#print axioms original_Hamilton_full_moving_filled_line_rows
#print axioms original_Hamilton_full_moving_correction_reads_prescribed_rows
end SAQG.Sections.Gravity.MaterialGramConnection
