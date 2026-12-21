import Release.CentreRetardedMultiplier
import Release.CentreCompactGreen
import Release.RepresentedMassResolventPair
import Release.CentrePositiveResolvent

namespace SAQG.Release.ShiftedMassSelfAdjoint
open MeasureTheory Set ContinuousLinearMap
open SAQG.Release.CentreFibreMeasure SAQG.Release.CentreRetardedMultiplier
open scoped InnerProductSpace LinearPMap Topology
noncomputable section
set_option maxHeartbeats 1400000

def RetardedGraphCertificate
    {D K X : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace X]
    (J : D →L[ℂ] K) (hJ : DenseRange J) : Prop :=
    let R := graphResolvent J
    ∃ hR : IsSelfAdjoint R,
      (∀ u w, (u,w)∈(representedMass J hJ).graph ↔ R (u+w)=u) ∧
      (∀ u, (vectorMeasure R hR u).real univ = ‖u‖^2) ∧
      (∀ u p t, (inner ℂ u (centreRetarded R p t u)).re =
        ∫ r : spectrum ℝ R, compactSine p t r ∂vectorMeasure R hR u) ∧
      (∀ (g : ℝ→X→ℝ) (F : Set X), IsClosed F →
        (∀ m ≥ 0, ∀ x ∉ F, g m x=0) → ∀ u,
        tsupport (geometricVectorGreen R hR g u) ⊆ F)

theorem retarded_from_contractive_graph
    {D K X : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace X]
    (J : D →L[ℂ] K) (hJ : DenseRange J) (hn : ‖J‖≤1) :
    RetardedGraphCertificate (X:=X) J hJ := by
  let R := graphResolvent J
  have hnR : ‖R‖≤1 := by
    have hh := ContinuousLinearMap.norm_adjoint_comp_self J.adjoint
    rw [ContinuousLinearMap.adjoint_adjoint] at hh
    rw [show R = graphResolvent J from rfl,graphResolvent,hh,LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg J)).trans (by simpa only [one_mul] using hn)
  have hpos : R.IsPositive := graphResolvent_positive J
  have hs : spectrum ℝ R ⊆ Icc 0 1 := fun r h =>
    ⟨spectrum_nonneg_of_nonneg hpos.nonneg h,
      (Real.le_norm_self r).trans ((spectrum.norm_le_norm_of_mem h).trans hnR)⟩
  let hR := hpos.isSelfAdjoint
  exact ⟨hR, representedMass_resolvent_pair_iff J hJ, vectorMeasure_mass R hR,
    fun u p t => centreRetarded_spectral R hR p t u, geometricVectorGreen_closed_future R hR hs⟩

#print axioms retarded_from_contractive_graph
end
end SAQG.Release.ShiftedMassSelfAdjoint
