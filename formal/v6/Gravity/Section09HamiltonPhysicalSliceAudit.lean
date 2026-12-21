import Gravity.Section09HamiltonPackedPathGerm
open Filter Set
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open scoped Topology Matrix Matrix.Norms.Operator
open SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
namespace SAQG.Sections.Gravity.Hamilton09
def hamiltonPhysicalSlice : Set MovingInput := {q | q.2=0}
theorem original_physical_slice_directional_fderiv
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f g : MovingInput→Z) (q : MovingInput) (hq : q∈hamiltonPhysicalSlice)
    (i : Fin 4) (df : DifferentiableAt ℝ f q) (dg : DifferentiableAt ℝ g q)
    (eq : f=ᶠ[𝓝[hamiltonPhysicalSlice] q]g) :
    fderiv ℝ f q (originalMaterialSpacetimeDirections i) =
      fderiv ℝ g q (originalMaterialSpacetimeDirections i) := by
  let v := originalMaterialSpacetimeDirections i
  let a := fun t : ℝ=>q+t • v
  have B : a 0=q := by simp [a]
  have A : HasDerivAt a v 0 := by
    simpa [a,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have all (t : ℝ) : a t∈hamiltonPhysicalSlice := by
    have v0 : v.2=0 := by fin_cases i <;> rfl
    change q.2+t • v.2=0
    change q.2=0 at hq
    rw [hq,v0,smul_zero,zero_add]
  have L : Tendsto a (𝓝 (0:ℝ)) (𝓝[hamiltonPhysicalSlice] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨B ▸ A.continuousAt.tendsto,Eventually.of_forall all⟩
  have F := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 A B.symm
  have G := dg.hasFDerivAt.comp_hasDerivAt_of_eq 0 A B.symm
  exact F.unique (G.congr_of_eventuallyEq (L.eventually eq))
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Quantum.CompactReference
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual
attribute [local irreducible] targetPair movingLaboratory movingU movingInv movingActualMark
theorem original_physical_slice_mark_germ (p : ChartParameters) {X Y : MovingInput→MovingInput}
    (q : MovingInput) (hq : q∈hamiltonPhysicalSlice)
    (dx : DifferentiableAt ℝ X q) (dy : DifferentiableAt ℝ Y q)
    (H : X=ᶠ[𝓝[hamiltonPhysicalSlice] q]Y) :
    actualHamiltonMark p X q=actualHamiltonMark p Y q := by
  unfold actualHamiltonMark
  rw [H.eq_of_nhdsWithin hq,original_physical_slice_directional_fderiv X Y q hq 3 dx dy H]

theorem original_physical_slice_metric_germ (p : ChartParameters) {X Y : MovingInput→MovingInput}
    (q : MovingInput) (hq : q∈hamiltonPhysicalSlice)
    (dx : DifferentiableAt ℝ X q) (dy : DifferentiableAt ℝ Y q)
    (DL : ∀ k,DifferentiableAt ℝ (fun x=>movingLaboratory p x k) (X q))
    (DU : DifferentiableAt ℝ (movingU p) (X q))
    (H : X=ᶠ[𝓝[hamiltonPhysicalSlice] q]Y) :
    actualHamiltonMetric p X q=actualHamiltonMetric p Y q := by
  have E := H.eq_of_nhdsWithin hq
  have V (i : Fin 4) :
      targetVelocity (movingLaboratory p∘X) (movingU p∘X) (movingInv p∘X) (d i) q =
        targetVelocity (movingLaboratory p∘Y) (movingU p∘Y) (movingInv p∘Y) (d i) q := by
    apply Prod.ext
    · funext k
      have dl := DL k
      have dr : DifferentiableAt ℝ (fun x=>movingLaboratory p x k) (Y q) := E ▸ dl
      exact original_physical_slice_directional_fderiv _ _ q hq i (dl.comp q dx) (dr.comp q dy)
        (H.mono (fun _ eq=>congrArg (fun w=>movingLaboratory p w k) eq))
    · change movingInv p (X q)*fderiv ℝ (movingU p∘X) q (d i) =
        movingInv p (Y q)*fderiv ℝ (movingU p∘Y) q (d i)
      have DUr : DifferentiableAt ℝ (movingU p) (Y q) := E ▸ DU
      rw [E]
      exact congrArg (fun A : M3=>movingInv p (Y q)*A)
        (original_physical_slice_directional_fderiv (movingU p ∘ X) (movingU p ∘ Y) q hq i
          (DU.comp q dx) (DUr.comp q dy) (H.mono (fun _ eq=>congrArg (movingU p) eq)))
  ext i j
  simp only [actualHamiltonMetric,Matrix.of_apply,inducedGram,V]

theorem original_physical_slice_pullback_germ {φ ψ : MovingInput→MovingInput}
    {g h : MovingInput→MaterialSmallMatrix} (q : MovingInput) (hq : q∈hamiltonPhysicalSlice)
    (dx : DifferentiableAt ℝ φ q) (dy : DifferentiableAt ℝ ψ q)
    (H : φ=ᶠ[𝓝[hamiltonPhysicalSlice] q]ψ) (G : g (ψ q)=h (ψ q)) :
    actualMaterialTensorPullback φ d e g q=actualMaterialTensorPullback ψ d e h q := by
  ext i j
  simp only [actualMaterialTensorPullback,actualMaterialCoordinateJacobian,Matrix.of_apply,
    H.eq_of_nhdsWithin hq,original_physical_slice_directional_fderiv φ ψ q hq _ dx dy H,G]
#print axioms original_physical_slice_directional_fderiv
#print axioms original_physical_slice_mark_germ
#print axioms original_physical_slice_metric_germ
#print axioms original_physical_slice_pullback_germ

theorem original_hamilton_normalized_site_mem_slice (x : TorusCover) :
    hNormalizedSite x∈hamiltonPhysicalSlice := rfl

theorem original_hamilton_slice_site_reconstruction {q : MovingInput}
    (hq : q∈hamiltonPhysicalSlice) :
    hNormalizedSite (spacetimeChart q.1)=q := by
  apply Prod.ext
  · exact spacetimeChart.symm_apply_apply q.1
  · exact hq.symm

theorem original_hamilton_slice_germ_of_normalized {A : Type*}
    (f g : MovingInput→A) (x : TorusCover)
    (H : f ∘ hNormalizedSite =ᶠ[𝓝 x] g ∘ hNormalizedSite) :
    f =ᶠ[𝓝[hamiltonPhysicalSlice] (hNormalizedSite x)] g := by
  have ht : Tendsto (fun q : MovingInput=>spacetimeChart q.1)
      (𝓝[hamiltonPhysicalSlice] (hNormalizedSite x)) (𝓝 x) := by
    have C : Continuous (fun q : MovingInput=>spacetimeChart q.1) := spacetimeChart.continuous.comp continuous_fst
    have h := (C.continuousAt (x:=hNormalizedSite x)).tendsto
    simpa only [Function.comp_apply,hNormalizedSite,spacetimeChart.apply_symm_apply] using h.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually H,eventually_mem_nhdsWithin (a:=hNormalizedSite x) (s:=hamiltonPhysicalSlice)]
    with q Eq hq
  change f (hNormalizedSite (spacetimeChart q.1))=g (hNormalizedSite (spacetimeChart q.1)) at Eq
  simpa only [original_hamilton_slice_site_reconstruction hq] using Eq

#print axioms original_hamilton_slice_germ_of_normalized
end SAQG.Sections.Gravity.Hamilton09

