import Dynamics.RingS2Crossing
import Dynamics.RingSeamOpenSmallLoadsBody

noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

theorem actual_singleStation_strict_open_load_family
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) :
    ∃ a₀ b₀ η : ℝ, a₀ < b₀ ∧ 0 < η ∧
      ∀ a b : ℝ, ∀ ha : 0 < a, ∀ hb : 0 < b, a < η → b < η →
      let P := singleAxialLoadedHeat S x a b ha hb
      let J := seamLogDensity P 1
      ∃ u ∈ Ioo a₀ b₀, deriv J u = 0 ∧ 0 < deriv (deriv J) u ∧
        ∀ v ∈ Icc a₀ b₀, v ≠ u → J u < J v := by
  apply actual_singleStation_open_from_weak_seed S x hx
  let m := singleLoadedBaseMass S x
  have hm : 0 < m := singleLoadedBaseMass_pos S x hx
  obtain ⟨u₀,hstat,hcurv,_⟩ := RingS2.weak_seam_nondegenerate_strict_minimum m hm
  exact ⟨u₀,hstat,hcurv⟩

#print axioms actual_singleStation_strict_open_load_family
end SAQG.Full.Dynamics
