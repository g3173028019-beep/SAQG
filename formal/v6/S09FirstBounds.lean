import S09Harmonic
import Gravity.MaterialActualHarmonicFiniteGradients

/-! §9, 2610–2652. Sharp source bounds at d²/S₀²=1/3 from the
actual compact geometric readouts, plus a uniform first-winding margin. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialPhaseBounds SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
namespace First

theorem normalized_bounds (r w : ℝ) (hr : |r| ≤ 1/2) (hw : |w| ≤ 1) :
    -(18:ℝ)/19 ≤ normalizedC1 (1/3) r ∧
    |normalizedC2 (1/3) r w| ≤ 3*Real.sqrt 3/16 := by
  have hD : 0 < opticalDen (1/3) r := by
    unfold opticalDen
    have := sq_nonneg r
    linarith
  have hrr : r^2 ≤ 1/4 := by
    have H := mul_nonneg (sub_nonneg.mpr hr) (show 0≤1/2+|r| by positivity)
    nlinarith [sq_abs r]
  constructor
  · unfold normalizedC1
    rw [le_div_iff₀ hD]
    unfold opticalDen
    linarith
  · unfold normalizedC2
    rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg 3),
      abs_of_pos (show (0:ℝ)<1-1/3 by norm_num),abs_of_pos (show 0<4*opticalDen (1/3) r by positivity)]
    apply (div_le_iff₀ (show 0<4*opticalDen (1/3) r by positivity)).2
    have t : 0≤Real.sqrt 3*(1-1/3) := mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_left hw (mul_nonneg t (abs_nonneg r))
    have h₂ := mul_le_mul_of_nonneg_left hr t
    have h₃ := mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg r)
    unfold opticalDen
    linarith

theorem physical_bounds (p : Reference) (h : SourceRange p) (hS : 0 < p.S0)
    (ratio : p.d^2/p.S0^2=1/3) :
    -(18:ℝ)/19 ≤ actualHarmonicPhysicalC₁ p ∧
    |actualHarmonicPhysicalC₂ p| ≤ 3*Real.sqrt 3/16 := by
  have hd := h.dpos
  have hk := h.κpos
  obtain ⟨u,v,hR⟩ := original_actual_R0_is_true_offblock_matrix p
  have hnorm : normSq p.κ (off u v) = 1 := by
    rw [← hR,normSq]
    exact (explicit_R0_geometry p h).1
  obtain ⟨hA,hM⟩ := actual_geometric_component_bounds p.κ p.d p.θ p.y u v hk hd
    h.compact_radius h.θpos h.θπ hnorm
  rw [←hR] at hA hM
  have hr : |originA p / p.d| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm]
    unfold originA
    linarith
  have hw : |actualM p.y p.κ p.d p.θ (R0 p) * Real.sqrt (2*p.κ)| ≤ 1 := by
    have hp : 0 < Real.sqrt (2*p.κ) := by positivity
    rw [abs_mul,abs_of_pos hp]
    exact (le_div_iff₀ hp).mp hM
  obtain ⟨j,k⟩ := original_actual_H0_angular_projection_coefficients p h
  obtain ⟨_,a,b⟩ := physical_optical_normalization p.S0 p.d p.κ (originA p)
    (actualM p.y p.κ p.d p.θ (R0 p)) hS hd hk h.radius h.compact_radius
  unfold actualHarmonicPhysicalC₁ actualHarmonicPhysicalC₂
  rw [j,k,a,b,ratio]
  exact normalized_bounds _ _ hr hw

theorem minor_margin (c₁ c₂ y : ℝ)
    (h₁ : -(18:ℝ)/19 ≤ c₁) (h₂ : |c₂| ≤ 3*Real.sqrt 3/16) :
    (1:ℝ)/50 ≤ sourceLeadingHarmonicMinor 1 c₁ c₂ y := by
  have hsq : c₂^2 ≤ 27/256 := by
    have u := mul_self_le_mul_self (abs_nonneg c₂) h₂
    rw [← sq,sq_abs,←sq,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at u
    linarith
  have a := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (Real.cos y))
  have b := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.cos y))
  have d := sq_nonneg (9*Real.sin y + 5*c₂*Real.cos y)
  simp only [sourceLeadingHarmonicMinor,one_pow,div_one,one_mul]
  nlinarith only [a,b,d,Real.sin_sq_add_cos_sq y,sq_nonneg (Real.sin y),sq_nonneg (Real.cos y)]

theorem minor_pos (c₁ c₂ y : ℝ)
    (h₁ : -(18:ℝ)/19 ≤ c₁) (h₂ : |c₂| ≤ 3*Real.sqrt 3/16) :
    0 < sourceLeadingHarmonicMinor 1 c₁ c₂ y :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/50) (minor_margin c₁ c₂ y h₁ h₂)

theorem physical_margin (p : Reference) (h : SourceRange p) (hS : 0 < p.S0)
    (ratio : p.d^2/p.S0^2=1/3) :
    (1:ℝ)/50 ≤ sourceLeadingHarmonicMinor 1 (actualHarmonicPhysicalC₁ p)
      (actualHarmonicPhysicalC₂ p) p.y := by
  obtain ⟨h₁,h₂⟩ := physical_bounds p h hS ratio
  exact minor_margin _ _ _ h₁ h₂

#print axioms physical_bounds
#print axioms minor_pos
#print axioms physical_margin
end First
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
