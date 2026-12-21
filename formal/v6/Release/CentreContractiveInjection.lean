import Release.CentreGroupPredicate
import Release.PhysicalMassHilbert

/-! The dense closed energy graph has a contractive first projection.
One may obtain the centre unitary group directly from this projection,
without elaborating a dependent graph-isometry identity at the call site. -/
namespace SAQG.Release.CentreUnitaryCutoff
open SAQG.Release.ShiftedMassSelfAdjoint
open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contractive_injection_has_group (J : D→L[ℂ]H) (hd : DenseRange J) (hn : ‖J‖≤1) (p : ℝ) :
    HasFixedMomentumGroup (graphResolvent J) p := by
  let R := graphResolvent J
  have hR : IsSelfAdjoint R :=
    ContinuousLinearMap.isSelfAdjoint_iff'.2 (graphResolvent_adjoint_eq J)
  have hdR : DenseRange R := graphResolvent_denseRange J hd
  have hnR : ‖R‖≤1 := by
    have h := ContinuousLinearMap.norm_adjoint_comp_self J.adjoint
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    rw [show R = graphResolvent J from rfl,graphResolvent,h,LinearIsometryEquiv.norm_map]
    exact mul_le_one₀ hn (norm_nonneg _) hn
  have hs : spectrum ℝ R ⊆ Icc 0 1 := fun r h =>
    ⟨spectrum_nonneg_of_nonneg (graphResolvent_positive J).nonneg h,
      (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem h).trans hnR)⟩
  obtain ⟨V,hV,h0,hG⟩ := cutoffEvolution_unitary_group_exists R hR hs hdR p
  exact ⟨V,hV,h0,hG,cutoff_unitary_limit_strong_continuous R hR hs hdR p V hV⟩

#print axioms contractive_injection_has_group
end
end SAQG.Release.CentreUnitaryCutoff

namespace SAQG.Release.PhysicalMassHilbert
open MeasureTheory ContinuousLinearMap
open SAQG.Release.ShiftedMassSelfAdjoint SAQG.Release.RecordMassGraph
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
attribute [local irreducible] physicalEnergyGraph

theorem graphInput_norm_le_one (ν σ : Measure ℝ) (z : H ν) (χ : ℝ) (v : Incoming σ)
    (hκ : 0<1-χ*‖v‖^2) :
    ‖graphInput ν σ z χ v hκ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change ‖WithLp.fst (x : StatePair ν σ)‖ ≤ ‖(x : StatePair ν σ)‖
  exact WithLp.norm_fst_le (State ν σ) (x : StatePair ν σ)

#print axioms graphInput_norm_le_one
end
end SAQG.Release.PhysicalMassHilbert
