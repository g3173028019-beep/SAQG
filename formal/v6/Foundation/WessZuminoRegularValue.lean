import Foundation.WessZuminoDuffyMeasure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.DiscreteSubset

/-! A common regular value off the boundary for a finite family of
genuine equal-dimensional C¹ chart maps of affine simplices. The
statement is local to an open target coordinate chart; no integer
degree or smooth-cycle integration pairing is posited. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

theorem wzClosedSimplex3_isCompact : IsCompact wzClosedSimplex3 := by
  have h0 : IsClosed {x : Real3 | ∀ i, 0 ≤ x i} := by
    rw [show {x : Real3 | ∀ i, 0 ≤ x i} = ⋂ i : Fin 3, {x : Real3 | 0 ≤ x i} by ext x; simp]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have h1 : IsClosed {x : Real3 | x 0 + x 1 + x 2 ≤ 1} :=
    isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const
  refine (isCompact_Icc (a := (0 : Real3)) (b := 1)).of_isClosed_subset (h0.inter h1) ?_
  intro x hx
  refine ⟨hx.1,?_⟩
  intro i
  have h0 := hx.1 (0 : Fin 3)
  have h1 := hx.1 (1 : Fin 3)
  have h2 := hx.1 (2 : Fin 3)
  have hs := hx.2
  change x 0 + x 1 + x 2 ≤ 1 at hs
  fin_cases i
  · change x (0 : Fin 3) ≤ (1 : ℝ)
    linarith
  · change x (1 : Fin 3) ≤ (1 : ℝ)
    linarith
  · change x (2 : Fin 3) ≤ (1 : ℝ)
    linarith

theorem wzSimplexBoundary_volume_zero : volume (wzClosedSimplex3 \ wzOpenSimplex3) = 0 := by
  have h : ∀ᵐ x ∂(volume : Measure Real3), x ∉ wzClosedSimplex3 \ wzOpenSimplex3 := by
    filter_upwards [wzOpenSimplex3_ae_eq_closed] with x hx hb
    exact hb.2 (hx.mpr hb.1)
  exact compl_mem_ae_iff.mp h

/-- Sard and null boundary avoidance for every member of the finite family,
in any nonempty open region of the common target chart. -/
theorem wzCommonRegularValueOn {ι : Type*} [Finite ι] (f : ι → Real3 → Real3)
    (D : ι → Set Real3) (hD : ∀ a, IsOpen (D a))
    (hf : ∀ a, DifferentiableOn ℝ (f a) (D a))
    (O : Set Real3) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, ∀ a x, x ∈ wzClosedSimplex3 → x ∈ D a → f a x = y →
      x ∈ wzOpenSimplex3 ∧ (fderiv ℝ (f a) x).det ≠ 0 := by
  classical
  let B (a : ι) : Set Real3 := (wzClosedSimplex3 \ wzOpenSimplex3) ∩ D a
  let C (a : ι) : Set Real3 := {x ∈ wzClosedSimplex3 ∩ D a | (fderiv ℝ (f a) x).det = 0}
  let N := (⋃ a, f a '' B a) ∪ (⋃ a, f a '' C a)
  have hB (a : ι) : volume (f a '' B a) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (volume : Measure Real3)
      ((hf a).mono inter_subset_right) (measure_mono_null inter_subset_left wzSimplexBoundary_volume_zero)
  have hC (a : ι) : volume (f a '' C a) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure Real3)
      (fun x hx => ((hf a x hx.1.2).differentiableAt
        ((hD a).mem_nhds hx.1.2)).hasFDerivAt.hasFDerivWithinAt) (fun _ hx => hx.2)
  have hN : volume N = 0 := measure_union_null (measure_iUnion_null hB) (measure_iUnion_null hC)
  have hnon : (O \ N).Nonempty := by
    by_contra he
    apply hO.measure_ne_zero (volume : Measure Real3) hne
    apply measure_mono_null _ hN
    intro y hy
    by_contra hn
    exact he ⟨y,hy,hn⟩
  obtain ⟨y,hy,hyn⟩ := hnon
  refine ⟨y,hy,?_⟩
  intro a x hx hd he
  constructor
  · by_contra hb
    exact hyn (Or.inl (mem_iUnion_of_mem a ⟨x,⟨⟨hx,hb⟩,hd⟩,he⟩))
  · intro hc
    exact hyn (Or.inr (mem_iUnion_of_mem a ⟨x,⟨⟨hx,hd⟩,hc⟩,he⟩))

theorem wzCommonRegularValue {ι : Type*} [Finite ι] (f : ι → Real3 → Real3)
    (hf : ∀ a, Differentiable ℝ (f a)) (O : Set Real3) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, ∀ a x, x ∈ wzClosedSimplex3 → f a x = y →
      x ∈ wzOpenSimplex3 ∧ (fderiv ℝ (f a) x).det ≠ 0 := by
  obtain ⟨y,hy,h⟩ := wzCommonRegularValueOn f (fun _ => univ)
    (fun _ => isOpen_univ) (fun a => (hf a).differentiableOn) O hO hne
  exact ⟨y,hy,fun a x hx he => h a x hx (mem_univ x) he⟩

/-- Inverse function theorem gives a genuine local branch for each regular
preimage, with the original map as the forward partial homeomorphism. -/
theorem wzRegularLocalInverse (f : Real3 → Real3) (x : Real3)
    (hf : ContDiffAt ℝ 1 f x) (hx : (fderiv ℝ f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph Real3 Real3, (e : Real3 → Real3) = f ∧
      x ∈ e.source ∧ f x ∈ e.target := by
  let L := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hx
  have hF : HasFDerivAt f (L : Real3 →L[ℝ] Real3) x := by
    simpa [L] using (hf.differentiableAt (by decide)).hasFDerivAt
  exact ⟨hf.toOpenPartialHomeomorph f hF one_ne_zero,rfl,
    hf.mem_toOpenPartialHomeomorph_source hF one_ne_zero,
    hf.image_mem_toOpenPartialHomeomorph_target hF one_ne_zero⟩

/-- A compact set of regular preimages is finite, even if the chart is only
smooth locally near those actual preimages. -/
theorem wzRegularFiber_finite_of_compact (f : Real3 → Real3) (K : Set Real3) (hK : IsCompact K)
    (y : Real3) (hfy : ∀ x ∈ K, f x = y)
    (hr : ∀ x ∈ K, ContDiffAt ℝ 1 f x ∧ (fderiv ℝ f x).det ≠ 0) : K.Finite := by
  refine hK.finite (IsDiscrete.of_nhdsWithin ?_)
  intro x hx
  obtain ⟨e,ef,hxs,_⟩ := wzRegularLocalInverse f x (hr x hx).1 (hr x hx).2
  apply le_pure_iff.2
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.2
  refine ⟨e.source,e.open_source.mem_nhds hxs,?_⟩
  intro z hz
  have he : e z = e x := by
    rw [ef,hfy z hz.2,hfy x hx]
  exact e.injOn hz.1 hxs he

theorem wzRegularFiber_finite (f : Real3 → Real3) (hf : ContDiff ℝ 1 f) (y : Real3)
    (hr : ∀ x ∈ wzClosedSimplex3, f x = y → (fderiv ℝ f x).det ≠ 0) :
    {x ∈ wzClosedSimplex3 | f x = y}.Finite := by
  let K : Set Real3 := {x ∈ wzClosedSimplex3 | f x = y}
  have hK : IsCompact K :=
    wzClosedSimplex3_isCompact.inter_right (isClosed_eq hf.continuous continuous_const)
  exact wzRegularFiber_finite_of_compact f K hK y (fun _ hx => hx.2)
    (fun x hx => ⟨hf.contDiffAt,hr x hx.1 hx.2⟩)

end SAQG.Foundation.WessZumino
