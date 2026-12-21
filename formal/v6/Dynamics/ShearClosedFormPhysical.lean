import Dynamics.ShearClosedForm
import Dynamics.ShearMeasuredFirstMoment
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! §15.3 density, unique common coordinate on the actual measured
spectrum, and quantitative orthogonal-gap comparison. -/
namespace SAQG.Full.Dynamics
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 470000

private instance local_shear_phys_finite (P : PositiveShearMeasure) : IsFiniteMeasure P.mu := P.finite

theorem shear_relative_range_dense (P : PositiveShearMeasure) :
    DenseRange (energyRelativeL P) := by
  let K := LinearMap.range (energyRelativeL P : ShearL2 P→ₗ[ℝ]ShearL2 P)
  have Z : Kᗮ=⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro v hv
    have H := (Submodule.mem_orthogonal K v).1 hv (energyRelativeL P v) ⟨v,rfl⟩
    rw [MeasureTheory.L2.inner_def] at H
    have J : Integrable (fun s => ⟪energyRelative P v s, v s⟫_ℝ) P.mu :=
      MeasureTheory.L2.integrable_inner (energyRelative P v) v
    have P0 : 0≤ᵐ[P.mu] (fun s => ⟪energyRelative P v s, v s⟫_ℝ) := by
      filter_upwards [energy_relative_ae P v,P.gap] with s e h
      rw [e,Real.inner_apply,mul_assoc]
      exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (mul_self_nonneg _)
    have E := (integral_eq_zero_iff_of_nonneg_ae P0 J).1 H
    apply Lp.ext
    filter_upwards [E,Lp.coeFn_zero ℝ 2 P.mu,energy_relative_ae P v,P.gap] with s h z a g
    have pp := Real.sqrt_pos.2 (P.gap_pos.trans_le g)
    change ⟪energyRelative P v s, v s⟫_ℝ=0 at h
    rw [a,Real.inner_apply,mul_assoc] at h
    exact (mul_self_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (inv_ne_zero pp.ne'))).trans z.symm
  have D : K.topologicalClosure=⊤ := (K.topologicalClosure_eq_top_iff).2 Z
  intro v
  have B : v∈K.topologicalClosure := (D.symm ▸ (show v∈(⊤ : Submodule ℝ (ShearL2 P)) from trivial))
  change v ∈ closure (K : Set (ShearL2 P))
  rw [← Submodule.topologicalClosure_coe]
  exact B

theorem shear_displacement_domain_dense (P : PositiveShearMeasure) :
    DenseRange (shearDisplacementL P) := by
  intro v
  refine closure_mono ?_ (shear_relative_range_dense P v)
  rintro w ⟨j,rfl⟩
  refine ⟨(0,j),?_⟩
  change Lp.const 2 P.mu 0+energyRelative P j=energyRelative P j
  simp only [map_zero,zero_add]

def shearCommonLine (P : PositiveShearMeasure) : Submodule ℝ (ShearL2 P) :=
  ℝ ∙ Lp.const 2 P.mu (1:ℝ)

instance shearCommonLine_projection (P : PositiveShearMeasure) : (shearCommonLine P).HasOrthogonalProjection := by
  unfold shearCommonLine
  let _ : FiniteDimensional ℝ (ℝ ∙ (Lp.const 2 P.mu (1:ℝ))) := FiniteDimensional.span_singleton ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

theorem shear_form_gap_orthogonal (P : PositiveShearMeasure) (v : ℝ×ShearL2 P) :
    P.minGap * ‖shearDisplacementL P v-(shearCommonLine P).starProjection (shearDisplacementL P v)‖^2 ≤
      ∫ s, s*(energyRelative P v.2 s)^2 ∂P.mu := by
  let K := shearCommonLine P
  let _ : K.HasOrthogonalProjection := inferInstanceAs (shearCommonLine P).HasOrthogonalProjection
  let Y := shearDisplacementL P v
  have H : (Lp.const 2 P.mu v.1 : ShearL2 P)∈K := by
    apply Submodule.mem_span_singleton.2
    refine ⟨v.1,?_⟩
    change v.1•Lp.constL 2 P.mu ℝ 1=Lp.constL 2 P.mu ℝ v.1
    rw [← map_smul,smul_eq_mul,mul_one]
  have Q : ‖Y-K.starProjection Y‖≤‖energyRelative P v.2‖ := by
    rw [Submodule.starProjection_minimal]
    have J : ‖Y-((⟨Lp.const 2 P.mu v.1,H⟩:K):ShearL2 P)‖=‖energyRelative P v.2‖ := by
      change ‖Lp.const 2 P.mu v.1+energyRelative P v.2-Lp.const 2 P.mu v.1‖=_
      rw [add_sub_cancel_left]
    rw [← J]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ _
  have N := Q.trans (energy_relative_norm P v.2)
  have W := pow_le_pow_left₀ (norm_nonneg _) N 2
  rw [(shear_energy_graph_relative_form P v.2).2]
  change P.minGap*‖Y-K.starProjection Y‖^2≤_
  calc
    _ ≤ P.minGap*(((Real.sqrt P.minGap)⁻¹)*‖v.2‖)^2 := mul_le_mul_of_nonneg_left W P.gap_pos.le
    _ = _ := by
      rw [mul_pow,inv_pow,Real.sq_sqrt P.gap_pos.le]
      field_simp [P.gap_pos.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem actual_mixed_closed_form_unique_domain (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    Function.Injective (shearDisplacementL P)∧DenseRange (shearDisplacementL P) ∧
      IsClosed (Set.range (shearEnergyGraph P)) := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have I := MeasuredFirstShearMoment.mixed_loaded_first_moment_not_integrable S x a b δ hx ha hb hd hg
  have nonzero : P.mu≠0 := by
    intro h
    apply I
    change Integrable (fun s : ℝ => s) P.mu
    rw [h]
    exact integrable_zero_measure
  have hp : 0<P.mass := ENNReal.toReal_pos (Measure.measure_univ_pos.2 nonzero).ne' (measure_lt_top _ _).ne
  exact ⟨shear_unique_decomposition_if_first_moment_infinite P I,shear_displacement_domain_dense P,
    shear_common_energy_form_closed P hp⟩

#print axioms shear_relative_range_dense
#print axioms shear_form_gap_orthogonal
#print axioms actual_mixed_closed_form_unique_domain
end
end SAQG.Full.Dynamics
