import Gravity.MaterialActualNativeAxialCancellation

/-! Full exterior readout differential on the actual supported chart
data. Fields are freely varied outside, not divided by a small cutoff.
The material displacement is cut off near the readout collar and its
axial image, and the coordinate displacement is cut off at that image. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

def nativeMaterialExteriorMetric (p : ChartParameters) (d : Fin 4→MovingInput)
    (e : Fin 4→MovingInput→L[ℝ]ℝ) (ψ : MovingInput→MovingInput)
    (W : MovingInput→MovingInput) (ξ : MovingInput→Fin 4→ℝ)
    (χ : MovingInput→ℝ) (E h : MovingInput→MaterialSmallMatrix) (t : ℝ) (q : MovingInput) :
    MaterialSmallMatrix :=
  χ q • actualMaterialTensorPullback (materialAxialRetreat d ξ t ∘ ψ) d e
    (fun x=>nativeMaterialVariationMetric p d W (t,x)) q+
    (1-χ q) • (E q+t • h q)

def nativeMaterialExteriorMark (p : ChartParameters) (dy : MovingInput)
    (W : MovingInput→MovingInput) (χ E m : MovingInput→ℝ) (t : ℝ) (q : MovingInput) : ℝ :=
  χ q*nativeMaterialVariationMark p dy W (t,q)+(1-χ q)*(E q+t*m q)

private theorem native_exterior_mark_germ (p : ChartParameters) (dy : MovingInput)
    {W V : MovingInput→MovingInput} {q : MovingInput} (g : V=ᶠ[𝓝 q]W) :
    nativeMaterialMarkResponse p dy V q=nativeMaterialMarkResponse p dy W q := by
  unfold nativeMaterialMarkResponse
  rw [g.eq_of_nhds,g.fderiv_eq]

private theorem native_exterior_metric_germ (p : ChartParameters) (d : Fin 4→MovingInput)
    {W V : MovingInput→MovingInput} {q : MovingInput} (g : V=ᶠ[𝓝 q]W) (a b : Fin 4) :
    materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeMaterialAmbientDirection p V) (d a) (d b) q =
    materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeMaterialAmbientDirection p W) (d a) (d b) q :=
  original_actual_metric_differential_germ p.κ (movingLaboratory p) (movingU p) (movingInv p)
    (g.mono (fun x hx=>congrArg (fun u=>targetVelocity (movingLaboratory p) (movingU p) (movingInv p) u x)
      hx)) (d a) (d b)

private theorem native_exterior_lie_germ (p : ChartParameters) (d : Fin 4→MovingInput)
    {ξ ζ : MovingInput→Fin 4→ℝ} {q : MovingInput} (g : ζ=ᶠ[𝓝 q]ξ) (a b : Fin 4) :
    actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ζ a b q =
    actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ a b q := by
  unfold actualMaterialLieMetric scalarPartial
  have H (k : Fin 4) : (fun x=>ζ x k) =ᶠ[𝓝 q] (fun x=>ξ x k) :=
    g.mono (fun x hx=>congrFun hx k)
  rw [g.eq_of_nhds]
  apply Finset.sum_congr rfl
  intro k _
  rw [(H k).fderiv_eq]

/-- Simultaneous right-inverse identity in all output rows, on the
whole represented domain after blending with the actual free exterior
fields. The cutoff support can be strictly smaller than the checked
physical collar; no response assumption is used elsewhere. -/
theorem original_actual_native_material_exterior_joint_response
    (p : ChartParameters) (d : Fin 4→MovingInput) (e : Fin 4→MovingInput→L[ℝ]ℝ)
    (dy : MovingInput) (ψ Φ : MovingInput→MovingInput)
    (h E : MovingInput→MaterialSmallMatrix) (m Em : MovingInput→ℝ)
    (ξ : MovingInput→Fin 4→ℝ) (W : MovingInput→MovingInput)
    (χ η ζ : MovingInput→ℝ)
    (hd : ∀ a b,e a (d b)= if a=b then 1 else 0)
    (cut1 : ∀ q∈tsupport χ,η=ᶠ[𝓝 q](fun _=>1))
    (cut2 : ∀ q∈tsupport χ,η=ᶠ[𝓝 (ψ q)](fun _=>1))
    (cut3 : ∀ q∈tsupport χ,ζ=ᶠ[𝓝 (ψ q)](fun _=>1))
    (hψ : ∀ q∈tsupport χ,DifferentiableAt ℝ ψ q ∧ DifferentiableAt ℝ Φ (ψ q) ∧
      RespectsMaterialCoordinatePlane ψ d e q ∧ (Φ ∘ ψ =ᶠ[𝓝 q] id))
    (hξ : ∀ q∈tsupport χ,∀ k,DifferentiableAt ℝ (fun x=>ξ x k) (ψ q))
    (hW : ∀ q∈tsupport χ,∀ᶠ x in 𝓝 (ψ q),ContDiffAt ℝ ∞ W x ∧
      MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x)
    (hAt : ∀ q∈tsupport χ,DifferentiableAt ℝ W q ∧
      DifferentiableAt ℝ (movingActualMark p) (q,dy))
    (markResponse : ∀ q∈tsupport χ,nativeMaterialMarkResponse p dy W q=m q)
    (metricResponse : ∀ q∈tsupport χ,∀ a b,
      materialMetricVariation p.κ (movingLaboratory p) (movingU p) (movingInv p)
        (nativeMaterialAmbientDirection p W) (d a) (d b) (ψ q) =
        actualMaterialTensorPullback Φ d e h (ψ q) a b+
          actualMaterialLieMetric p.κ (movingLaboratory p) (movingU p) (movingInv p) d ξ a b (ψ q)) :
    let V := fun x=>η x • W x
    let v := fun x=>ζ x • ξ x
    (∀ q i j,HasDerivAt (fun t=>nativeMaterialExteriorMetric p d e ψ V v χ E h t q i j) (h q i j) 0) ∧
    (∀ q,HasDerivAt (fun t=>nativeMaterialExteriorMark p dy V χ Em m t q) (m q) 0) ∧
    tsupport V⊆tsupport η ∧ tsupport v⊆tsupport ζ := by
  intro V v
  have vg (x : MovingInput) (hx : η=ᶠ[𝓝 x](fun _=>1)) : V=ᶠ[𝓝 x]W :=
    hx.mono (fun t ht=>show η t • W t=W t by rw [ht,one_smul])
  have inner (q : MovingInput) (hq : q∈tsupport χ) (i j : Fin 4) :
      HasDerivAt (fun t=>actualMaterialTensorPullback (materialAxialRetreat d v t ∘ ψ) d e
        (fun x=>nativeMaterialVariationMetric p d V (t,x)) q i j) (h q i j) 0 ∧
      HasDerivAt (fun t=>nativeMaterialVariationMark p dy V (t,q)) (m q) 0 := by
    obtain ⟨A,B,C,I⟩ := hψ q hq
    have g₁ := vg q (cut1 q hq)
    have g₂ := vg (ψ q) (cut2 q hq)
    have g₃ : v=ᶠ[𝓝 (ψ q)]ξ := (cut3 q hq).mono
      (fun t ht=>show ζ t • ξ t=ξ t by rw [ht,one_smul])
    have S (k : Fin 4) : DifferentiableAt ℝ (fun x=>v x k) (ψ q) :=
      (hξ q hq k).congr_of_eventuallyEq (g₃.mono (fun x hx=>congrFun hx k))
    have T : ∀ᶠ x in 𝓝 (ψ q),ContDiffAt ℝ ∞ V x ∧
        MaterialSmoothFieldAt (movingLaboratory p) (movingU p) (movingInv p) x := by
      filter_upwards [hW q hq,eventually_eventually_nhds.mpr g₂] with x hx gx
      exact ⟨hx.1.congr_of_eventuallyEq gx,hx.2⟩
    refine original_actual_native_material_axial_cancellation p d e dy ψ Φ h m v V q i j
      hd A B C I S T ((hAt q hq).1.congr_of_eventuallyEq g₁) (hAt q hq).2 ?_ ?_
    · exact (native_exterior_mark_germ p dy g₁).trans (markResponse q hq)
    · intro a b
      rw [native_exterior_metric_germ p d g₂,native_exterior_lie_germ p d g₃]
      exact metricResponse q hq a b
  refine ⟨?_,?_,tsupport_smul_subset_left η W,tsupport_smul_subset_left ζ ξ⟩
  · intro q i j
    have E' := ((hasDerivAt_id (0:ℝ)).mul_const (h q i j)).const_add (E q i j)
    by_cases Z : χ q=0
    · simpa [nativeMaterialExteriorMetric,Matrix.add_apply,Matrix.smul_apply,Z] using E'
    · have D := ((inner q (subset_closure Z) i j).1.const_mul (χ q)).fun_add
        (E'.const_mul (1-χ q))
      have eq : χ q*h q i j+(1-χ q)*(1*h q i j)=h q i j := by ring
      simpa only [eq,nativeMaterialExteriorMetric,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,id_eq]
        using D
  · intro q
    have E' := ((hasDerivAt_id (0:ℝ)).mul_const (m q)).const_add (Em q)
    by_cases Z : χ q=0
    · simpa [nativeMaterialExteriorMark,Z] using E'
    · have D := ((inner q (subset_closure Z) 0 0).2.const_mul (χ q)).fun_add
        (E'.const_mul (1-χ q))
      have eq : χ q*m q+(1-χ q)*(1*m q)=m q := by ring
      simpa only [eq,nativeMaterialExteriorMark,id_eq] using D

#print axioms original_actual_native_material_exterior_joint_response
end SAQG.Sections.Gravity.MaterialGramConnection
