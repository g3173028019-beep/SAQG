import Gravity.Section08ActualHingeThirdAngleJets

/-! A common strict branch is stable on a small nonzero scale window.
The input is an actual compact frozen class of the registered wedges,
not arbitrary forward-scale strictness. This is the open-margin step
following the normalized BVP construction. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicRescaled
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem original_common_wedge_strict_small_scale_window
    (U : UniformChart (ℝ×(P×ℝ)) Coord)
    (U5 : ContDiff ℝ 5 U.normalizedEnergy) (K : Set (CommonWedgeControls P))
    (hK : IsCompact K) (T : ℝ)
    (margin : ∀ q∈K,∀ t∈Icc (-T) T,commonActualWedgeGram U (0,(q,t))∈wedgeStrict) :
    ∃ δ>0,∀ s∈Icc (-δ) δ,∀ q∈K,∀ t∈Icc (-T) T,
      commonActualWedgeGram U (s,(q,t))∈wedgeStrict := by
  let A := commonActualWedgeGram U
  let C := K ×ˢ Icc (-T) T
  have Cc : IsCompact C := hK.prod isCompact_Icc
  have op : IsOpen (A ⁻¹' wedgeStrict) :=
    isOpen_wedgeStrict.preimage (commonActualWedgeGram_C5 U U5).continuous
  have H : ({(0:ℝ)} : Set ℝ) ×ˢ C ⊆ A ⁻¹' wedgeStrict := by
    rintro ⟨s,q,t⟩ ⟨hs,hq,ht⟩
    have h : s=0 := mem_singleton_iff.mp hs
    subst s
    exact margin q hq t ht
  obtain ⟨U₁,V,oU,_oV,hU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton Cc op H
  obtain ⟨ε,hε,Sε⟩ := Metric.mem_nhds_iff.mp
    (oU.mem_nhds (hU (mem_singleton (0:ℝ))))
  refine ⟨ε/2,by linarith,?_⟩
  intro s hs q hq t ht
  have B : s ∈ ball (0:ℝ) ε := by
    have abs : |s|≤ε/2 := abs_le.mpr hs
    exact mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs]; linarith)
  exact hUV ⟨Sε B,hV ⟨hq,ht⟩⟩

#print axioms original_common_wedge_strict_small_scale_window
end
end SAQG.Sections.Gravity.ReggeInterpolation
