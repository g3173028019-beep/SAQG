import Release.Section35ActualCompactSlabEstimate
import Release.Section35ActualMassDifference
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual spacetime observation in the common product L² chart. The
half-density √J u puts each mass on the same Hilbert observation space,
without replacing physical spacetime volume by flat volume. Only the
standard compact scalar-slab input is used. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {X : Type*} [MeasurableSpace X]

def compactSlabMeasure (μ : Measure X) (T : ℝ) : Measure (ℝ×X) :=
  (volume.restrict (Icc 0 T)).prod μ

def observedHalfDensity (S : ℝ→MassSlice X) (z : ℝ×X) : ℝ :=
  Real.sqrt ((S z.1).volume z.2)*(S z.1).value z.2

omit [MeasurableSpace X] in
theorem original_half_density_energy_pointwise (S : ℝ→MassSlice X) (m : ℝ)
    (hm : 0≤m) (z : ℝ×X) (A : 0≤(S z.1).timeFlux z.2)
    (J : 0≤(S z.1).volume z.2) (G : 0≤(S z.1).gradientEnergy z.2) :
    observedHalfDensity S z ^ 2 ≤ massEnergyDensity (S z.1) m z.2 := by
  rw [observedHalfDensity,mul_pow,Real.sq_sqrt J]
  simpa only [one_mul,one_pow] using
    original_mass_difference_force_energy_bound (S z.1) m 1 hm z.2 A J G

private theorem real_L2_norm_sq (ρ : Measure (ℝ×X)) (f : ℝ×X→ℝ)
    (hf : MemLp f 2 ρ) : ‖hf.toLp f‖^2=∫ z,f z^2 ∂ρ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z h
  change inner ℝ (hf.toLp f z) (hf.toLp f z)=_
  rw [h,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem original_spacetime_half_density_norm_le_slice_energy
    (μ : Measure X) [SFinite μ] (T m : ℝ) (S : ℝ→MassSlice X) (hm : 0≤m)
    (U : AEStronglyMeasurable (observedHalfDensity S) (compactSlabMeasure μ T))
    (E : Integrable (fun z : ℝ×X=>massEnergyDensity (S z.1) m z.2) (compactSlabMeasure μ T))
    (P : ∀ᵐ z : ℝ×X ∂compactSlabMeasure μ T,
      0≤(S z.1).timeFlux z.2 ∧ 0≤(S z.1).volume z.2 ∧ 0≤(S z.1).gradientEnergy z.2) :
    ∃ hu : MemLp (observedHalfDensity S) 2 (compactSlabMeasure μ T),
      ‖hu.toLp (observedHalfDensity S)‖^2≤∫ t in Icc 0 T,integratedMassEnergy μ S m t := by
  have D := P.mono (fun z p=>original_half_density_energy_pointwise S m hm z p.1 p.2.1 p.2.2)
  have I : Integrable (fun z=>(observedHalfDensity S z)^2) (compactSlabMeasure μ T) := by
    refine E.mono' ((U.aemeasurable.pow_const 2).aestronglyMeasurable) ?_
    exact D.mono (fun z h=>by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  let hu := (memLp_two_iff_integrable_sq U).2 I
  refine ⟨hu,?_⟩
  rw [real_L2_norm_sq]
  refine (integral_mono_ae I E D).trans_eq ?_
  exact integral_prod _ E

/-- Integration across the native time slab (not just its final slice)
gives the actual L² observation bound available for compact tests. -/
theorem original_same_chart_compact_green_L2
    (μ : Measure X) [SFinite μ] (S : ℝ→MassSlice X) (m T C L B : ℝ)
    (hm : 0≤m) (hT : 0≤T) (hC : 0≤C) (hL : 0≤L) (hB : 0≤B)
    (D : ScalarCompactSlabData μ S m T C L)
    (F : ∀ t∈Ico (0:ℝ) T,(∫ x,(S t).volume x*((S t).source x)^2 ∂μ)≤B)
    (U : AEStronglyMeasurable (observedHalfDensity S) (compactSlabMeasure μ T))
    (E : Integrable (fun z : ℝ×X=>massEnergyDensity (S z.1) m z.2) (compactSlabMeasure μ T))
    (P : ∀ᵐ z : ℝ×X ∂compactSlabMeasure μ T,
      0≤(S z.1).timeFlux z.2 ∧ 0≤(S z.1).volume z.2 ∧ 0≤(S z.1).gradientEnergy z.2) :
    ∃ hu : MemLp (observedHalfDensity S) 2 (compactSlabMeasure μ T),
      ‖hu.toLp (observedHalfDensity S)‖^2≤T*gronwallBound 0 (C+1+2*L) B T := by
  obtain ⟨hu,Q⟩ := original_spacetime_half_density_norm_le_slice_energy μ T m S hm U E P
  let A := original_compact_slab_energy_comparison μ S m T C L B hm hC hL D F
  refine ⟨hu,Q.trans ?_⟩
  exact original_compact_slab_integrated_energy_bound _ _ T _ B hT (by positivity) hB
    A.zeroPast A.continuousEnergy A.derivativeEnergy A.balanceUpper

omit [MeasurableSpace X] in
theorem original_half_density_difference
    (S V W : ℝ→MassSlice X)
    (J : ∀ t x,(W t).volume x=(S t).volume x)
    (J' : ∀ t x,(V t).volume x=(S t).volume x)
    (U : ∀ t x,(W t).value x=(S t).value x-(V t).value x) :
    observedHalfDensity W=fun z=>observedHalfDensity S z-observedHalfDensity V z := by
  funext z
  simp only [observedHalfDensity,J,J',U,mul_sub]

theorem original_same_chart_compact_L2_test (ρ : Measure (ℝ×X))
    (u q : Lp ℝ 2 ρ) :
    |∫ z, u z*q z ∂ρ|≤‖u‖*‖q‖ := by
  have E : (∫ z,u z*q z ∂ρ)=inner ℝ u q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by
      change u z*q z=q z*u z
      exact mul_comm _ _)
  rw [E,←Real.norm_eq_abs]
  exact norm_inner_le_norm u q

#print axioms original_half_density_energy_pointwise
#print axioms original_spacetime_half_density_norm_le_slice_energy
#print axioms original_same_chart_compact_green_L2
#print axioms original_half_density_difference
#print axioms original_same_chart_compact_L2_test
end
end SAQG.Release.Section35

