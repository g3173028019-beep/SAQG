import Dynamics.OrderComplianceExposure
import Dynamics.CompliancePhysicalRightmost

/-! §20: the literal rectangle kernel that enters the stochastic
middle comparison is the very same kernel ordered against the rigid
one-gap control. Here neither F nor the probe fraction is refitted. -/
noncomputable section
open MeasureTheory Set
open SAQG.Quantum SAQG.Full.Dynamics.ComplianceCone
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalComplianceExposure (P : Support ℝ) (M x a b z : ℝ) :=
  pairCM M*z*(∫ q, literalComplianceRadial P (x+q.1+q.2) z ∂exposureMeasure a b)

theorem physicalRectangleCompliance_eq (a b s : ℝ) :
    physicalRectangleCompliance a b s = rectangleCompliance a b s := by
  unfold physicalRectangleCompliance rectangleCompliance moment
  simp only [pow_one]
  apply integral_congr_ae (.of_forall _)
  intro q
  congr 1
  ring

theorem originalComplianceExposure_exact_CDF (P : Support ℝ) (M x a b δ z : ℝ)
    (hd : 0<δ) (hg : ∀ i ∈ P.levels, δ ≤ i.mass^2) (hx : 0<x) (hz : 0≤z) :
    originalComplianceExposure P M x a b z =
      bareMovingResponse (guideCDF P δ hd hg).measure (fun y => x+y) M a b z := by
  unfold originalComplianceExposure bareMovingResponse
  rw [literalComplianceExposure_cdf_average P δ x a b z hd hg hx hz]
  simp only [physicalRectangleCompliance_eq,parameterFraction,shiftedPairMoment]
  rfl

theorem spectral_dynamics_inherits_actual_gap (S : SpectralPort ι) {δ : ℝ}
    (hg : ∀ i, δ≤S.mass i^2) :
    ∀ j ∈ S.dynamics.levels, δ≤j.mass^2 := by
  intro j hj
  change j ∈ ((Finset.univ : Finset ι).val.toList).map S.level at hj
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  exact hg k

theorem literal_compliance_vs_unique_physical_rigid (S : SpectralPort ι)
    (M x a b δ : ℝ) (hM : 0<M) (hx : 0<x) (ha : 0<a) (hb : 0<b)
    (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) (hs : baseVisibleSpread S) :
    ∃! r : ℝ, x+guideF S.dynamics 0<r ∧
      rectangleCompliance a b r=8*Real.pi*guideWorkJ S.dynamics x a b ∧
      ∀ z>0, originalComplianceExposure S.dynamics M x a b z<bareMatchedRigidResponse M a b r z := by
  have hg' := spectral_dynamics_inherits_actual_gap S hg
  have hs' := measuredSpread_implies_visible_levels S hs
  have h := actual_rigid_calibrated_rightmost S.dynamics M x a b δ hx ha hb hM hd hg' hs'
  obtain ⟨r,⟨hr,hC,hOrd⟩,hUnique⟩ := h
  refine ⟨r,⟨hr,hC,?_⟩,?_⟩
  · intro z hz
    rw [originalComplianceExposure_exact_CDF _ _ _ _ _ δ z hd hg' hx hz.le]
    exact hOrd z hz
  · rintro t ⟨ht,hT,hTO⟩
    apply hUnique t
    refine ⟨ht,hT,?_⟩
    intro z hz
    rw [← originalComplianceExposure_exact_CDF _ _ _ _ _ δ z hd hg' hx hz.le]
    exact hTO z hz

#print axioms spectral_dynamics_inherits_actual_gap
#print axioms originalComplianceExposure_exact_CDF
#print axioms literal_compliance_vs_unique_physical_rigid
end SAQG.Full.Dynamics
