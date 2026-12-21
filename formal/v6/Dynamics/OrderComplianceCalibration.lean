import Dynamics.OrderPairTime
import Dynamics.OrderVisible
import Dynamics.StaticGuide

/-! Identification of the literal compliance kernel with the
already verified moving Stieltjes law and its static calibration.
No effective rigid mass, clock term, or relaxed regulator is
introduced independently in this bridge. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped ENNReal
namespace SAQG.Full.Dynamics
local instance : SFinite ringTime := by unfold ringTime; infer_instance
local instance : IsProbabilityMeasure parameterMeasure := parameter_probability

def literalComplianceRadial (P : Support ℝ) (c z : ℝ) : ℝ :=
  ∫ u, ∫ L, ((guideF P L+c+parameterFraction u*z)^2)⁻¹ ∂ringTime ∂parameterMeasure

theorem literalComplianceRadial_stieltjes (P : Support ℝ) (δ c z : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    literalComplianceRadial P c z =
      ∫ u, ∫ y, (y+(c+parameterFraction u*z))⁻¹ ∂(guideCDF P δ hd hg).measure ∂parameterMeasure := by
  unfold literalComplianceRadial
  apply integral_congr_ae
  filter_upwards [parameter_ae] with u hu
  have hV : 0 ≤ parameterFraction u*z :=
    mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.2 hu.2.le)) hz
  have hM : 0 < guideF P 0 := by
    rw [guideF_matches P 0 le_rfl]
    exact inv_pos.2 (by simpa [compressedPort] using
      (compressedPort_bound P 0 0 δ le_rfl le_rfl hd hg).1)
  have h := guide_stieltjes_transform P δ (c+parameterFraction u*z) hd hg
    (add_pos_of_pos_of_nonneg hM (add_nonneg hc hV))
  change (∫ L, ((guideF P L+(c+parameterFraction u*z))^2)⁻¹ ∂ringTime)=_ at h
  simpa only [add_assoc] using h

/-- The ν continuation does not fit another low-frequency strength:
the literal zero response integrates to exactly the original guide work. -/
theorem literalCompliance_exposure_zero (P : Support ℝ) (δ x a b : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ r, literalComplianceRadial P (x+r.1+r.2) 0 ∂exposureMeasure a b) =
      8*Real.pi*guideWorkJ P x a b := by
  rw [static_guide_full_stieltjes P x a b δ hx ha hb hd hg]
  apply integral_congr_ae
  filter_upwards [exposure_support_inner a b] with r hr
  have hc : 0 ≤ x+r.1+r.2 := by linarith [hr.1.1,hr.2.1]
  rw [literalComplianceRadial_stieltjes P δ (x+r.1+r.2) 0 hd hg hc le_rfl]
  simp only [mul_zero,add_zero,integral_const,probReal_univ,one_smul]

theorem literalComplianceRadial_eq_same_feynman (P : Support ℝ) (δ c z : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    literalComplianceRadial P c z =
      ∫ u, ∫ y, (y+(c+u*(1-u)*z))⁻¹ ∂(guideCDF P δ hd hg).measure
        ∂(volume.restrict (Ioc (0:ℝ) 1)) := by
  exact literalComplianceRadial_stieltjes P δ c z hd hg hc hz

theorem literalCompliance_common_F (P : Support ℝ) (M δ x a b : ℝ)
    (hd : 0 < δ) (hg : ∀ j ∈ P.levels, δ ≤ j.mass^2)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    M/(32*Real.pi^2)*(∫ r, literalComplianceRadial P (x+r.1+r.2) 0 ∂exposureMeasure a b) =
      M*guideWorkJ P x a b/(4*Real.pi) := by
  rw [literalCompliance_exposure_zero P δ x a b hd hg hx ha hb]
  field_simp [Real.pi_ne_zero] <;> ring

/-- The identical visible-spread criterion for the root's rightmost
measured rigid comparison, expressed in the manuscript's level list. -/
theorem measuredSpread_implies_visible_levels {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SpectralPort ι) (hs : baseVisibleSpread S) :
    ∃ i ∈ S.dynamics.levels, ∃ j ∈ S.dynamics.levels,
      0 < i.weight ∧ 0 < j.weight ∧ i.mass ≠ j.mass := by
  obtain ⟨i,j,hi,hj,hij⟩ := hs
  have hp (k : ι) (hk : 0 < S.w k) : 0 < S.p k := by
    by_contra! h
    have h₀ := le_antisymm h (S.p_nonneg k)
    simp [SpectralPort.w,h₀] at hk
  have hmem (k : ι) : S.level k ∈ S.dynamics.levels := by
    change S.level k ∈ ((Finset.univ : Finset ι).val.toList).map S.level
    exact List.mem_map.2 ⟨k,by simp,rfl⟩
  exact ⟨S.level i,hmem i,S.level j,hmem j,hp i hi,hp j hj,
    (fun h => hij (congrArg (fun t : ℝ => t^2) h))⟩

#print axioms measuredSpread_implies_visible_levels
#print axioms literalCompliance_common_F
#print axioms literalComplianceRadial_stieltjes
#print axioms literalCompliance_exposure_zero
end SAQG.Full.Dynamics
