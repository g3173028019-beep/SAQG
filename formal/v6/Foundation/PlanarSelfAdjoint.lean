import Foundation.PlanarResolvent
import Foundation.SelfAdjointGraph

/-! Self-adjointness of the full (all angular fibres) physical planar
dilation generator, its quadratic energy, and the prepared bounded
rank-one perturbation. We use both imaginary shifts, not an assumed
self-adjoint closure. -/
set_option autoImplicit false
namespace SAQG.Foundation.PlanarSelfAdjoint
open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
open AreaHilbert LogPolar PlanarFourier PlanarResolvent
open MultiplierOperator PhysicalContactSpectrum



section RealMultiplication
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

noncomputable def realGraph (μ : Measure X) (m : X → ℝ) : Submodule ℂ (L2C μ × L2C μ) :=
  MultiplierOperator.graph (fun x => (m x : ℂ))

theorem realGraph_single (m : X → ℝ) : SingleValued (realGraph μ m) := by
  rintro ⟨f,g⟩ h hf
  change f = 0 at hf
  subst f
  apply Lp.ext
  change ∀ᵐ x ∂μ, g x = (m x : ℂ)*(0 : L2C μ) x at h
  filter_upwards [h,Lp.coeFn_zero ℂ 2 μ] with x hx hz
  rw [hz] at hx ⊢
  simpa using hx

theorem realGraph_symmetric (m : X → ℝ) : SymmetricGraph (realGraph μ m) := by
  intro x a y b hx hy
  change ∀ᵐ p ∂μ, a p = (m p : ℂ)*x p at hx
  change ∀ᵐ p ∂μ, b p = (m p : ℂ)*y p at hy
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hy] with p ha hb
  rw [ha,hb]
  simp [RCLike.inner_apply]
  ring

theorem realGraph_shift_onto (m : X → ℝ) (hm : Measurable m) (a : ℂ)
    (ha : |a.im| = 1) : ShiftOnto (realGraph μ m) a := by
  have hA (x : X) : 1 ≤ ‖(m x : ℂ)+a‖ := by
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add,ha] using Complex.abs_im_le_norm ((m x : ℂ)+a)
  have hn (x : X) : (m x : ℂ)+a ≠ 0 := by
    intro h
    have hh := hA x
    rw [h,norm_zero] at hh
    norm_num at hh
  have hB (x : X) : ‖((m x : ℂ)+a)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hA x)
  have hM : Measurable (fun x => ((m x : ℂ)+a)⁻¹) :=
    ((Complex.continuous_ofReal.measurable.comp hm).add measurable_const).inv
  intro v
  let f : L2C μ := boundedMul hM hB v
  refine ⟨f,v-a • f,?_,sub_add_cancel _ _⟩
  apply (graph_described_as_level (fun x => (m x : ℂ)) a hn hM hB (f,v-a • f)).2
  change boundedMul hM hB (v-a • f+a • f) = f
  rw [sub_add_cancel]

theorem realGraph_adjoint (m : X → ℝ) (hm : Measurable m) :
    (realGraph μ m).adjoint = realGraph μ m :=
  adjoint_graph_of_two_shifts _ (realGraph_symmetric m)
    (realGraph_shift_onto m hm Complex.I (by simp))
    (realGraph_shift_onto m hm (-Complex.I) (by simp))

end RealMultiplication

theorem planarGraph_real_mem {m : ℝ×ℝ → ℝ} {x y : PlanarL2} :
    (x,y) ∈ planarGraph (fun p => (m p : ℂ)) ↔
      (planeFourier x,planeFourier y) ∈ realGraph cyl m := Iff.rfl

theorem planarGraph_real_single (m : ℝ×ℝ → ℝ) :
    SingleValued (planarGraph (fun p => (m p : ℂ))) := by
  rintro ⟨x,y⟩ hxy hx
  apply planeFourier.injective
  rw [map_zero]
  apply realGraph_single (μ := cyl) m (planeFourier x,planeFourier y) (planarGraph_real_mem.mp hxy)
  change planeFourier x = 0
  change x = 0 at hx
  rw [hx,map_zero]

theorem planarGraph_real_symmetric (m : ℝ×ℝ → ℝ) :
    SymmetricGraph (planarGraph (fun p => (m p : ℂ))) := by
  intro x a y b hx hy
  rw [← planeFourier.inner_map_map a y, ← planeFourier.inner_map_map x b]
  exact realGraph_symmetric m _ _ _ _ (planarGraph_real_mem.mp hx) (planarGraph_real_mem.mp hy)

theorem planarGraph_real_shift_onto (m : ℝ×ℝ → ℝ) (hm : Measurable m) (a : ℂ)
    (ha : |a.im| = 1) : ShiftOnto (planarGraph (fun p => (m p : ℂ))) a := by
  intro v
  obtain ⟨x,y,hxy,he⟩ := realGraph_shift_onto (μ := cyl) m hm a ha (planeFourier v)
  refine ⟨planeFourier.symm x,planeFourier.symm y,?_,?_⟩
  · apply planarGraph_real_mem.mpr
    simpa only [planeFourier.apply_symm_apply] using hxy
  · apply planeFourier.injective
    simpa only [map_add,map_smul,planeFourier.apply_symm_apply] using he

theorem planarGraph_real_adjoint (m : ℝ×ℝ → ℝ) (hm : Measurable m) :
    (planarGraph (fun p => (m p : ℂ))).adjoint = planarGraph (fun p => (m p : ℂ)) :=
  adjoint_graph_of_two_shifts _ (planarGraph_real_symmetric m)
    (planarGraph_real_shift_onto m hm Complex.I (by simp))
    (planarGraph_real_shift_onto m hm (-Complex.I) (by simp))

theorem planarDilation_isSelfAdjoint : IsSelfAdjoint planarDilationGraph.toLinearPMap :=
  actual_selfAdjoint_of_graph _ (planarGraph_real_single _) (planarGraph_real_adjoint _
    (measurable_const.mul measurable_fst))

noncomputable def canonicalSquareGraph (lam E : ℝ) : Submodule ℂ (PlanarL2×PlanarL2) :=
  planarGraph (fun p => (squareWeight lam E p : ℂ))

theorem canonicalSquare_isSelfAdjoint (lam E : ℝ) :
    IsSelfAdjoint (canonicalSquareGraph lam E).toLinearPMap :=
  actual_selfAdjoint_of_graph _ (planarGraph_real_single _) (planarGraph_real_adjoint _
    (squareWeight_continuous lam E).measurable)

noncomputable def rankPerturbation (J : ℝ) (Ω : PlanarL2) : PlanarL2 →L[ℂ] PlanarL2 :=
  (-J : ℂ) • InnerProductSpace.rankOne ℂ Ω Ω

theorem rankPerturbation_symmetric (J : ℝ) (Ω x y : PlanarL2) :
    inner ℂ (rankPerturbation J Ω x) y = inner ℂ x (rankPerturbation J Ω y) := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  have hA : ContinuousLinearMap.adjoint (rankPerturbation J Ω) = rankPerturbation J Ω := by
    unfold rankPerturbation
    rw [map_smulₛₗ,InnerProductSpace.adjoint_rankOne]
    simp
  rw [hA]

noncomputable def canonicalHamiltonianGraph {w : ℝ} (hw : 0 < w)
    (a₁ a₂ lam E₀ J : ℝ) : Submodule ℂ (PlanarL2×PlanarL2) :=
  perturbGraph (canonicalSquareGraph lam (E₀+J)) (rankPerturbation J (planarPrepared hw a₁ a₂))

/-- The actual prepared-plane H(a)=E₀+λL²+J(1−P_a), with no abstract
self-adjointness premise. The bounded perturbation preserves the real
quadratic multiplier's full maximal domain. -/
theorem canonicalHamiltonian_isSelfAdjoint {w : ℝ} (hw : 0 < w)
    (a₁ a₂ lam E₀ J : ℝ) : IsSelfAdjoint (canonicalHamiltonianGraph hw a₁ a₂ lam E₀ J).toLinearPMap := by
  apply actual_selfAdjoint_of_graph
  · exact perturbGraph_single (planarGraph_real_single _) _
  · exact perturbGraph_adjoint _ _ (rankPerturbation_symmetric _ _)
      (planarGraph_real_adjoint _ (squareWeight_continuous _ _).measurable)

end SAQG.Foundation.PlanarSelfAdjoint
