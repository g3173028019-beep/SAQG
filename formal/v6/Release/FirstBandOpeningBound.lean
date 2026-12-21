import Release.ReleasedThresholdEdge
import Release.FirstBandProfile
import Release.MeasuredAllTimelike
import Dynamics.LowestLoadedRayleigh

/-! Transfer the actual first-window Abel representative to the lower
endpoint. This rules out an atom of the same positive released inverse
without making any claim at the upper endpoint or in later gaps. -/
namespace SAQG.Release.FirstBandOpeningBound
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredAllTimelike SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.ReleasedThresholdEdge SAQG.Release.MeasuredTimelike
open Set Filter MeasureTheory
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 650000

/-- The weighted density has its actual factor y-lo and a bounded
continuous coefficient on the closed opening slab. -/
theorem profile_weight_upper (R : ℝ → ℝ) (hR : Measurable R) (lo hi : ℝ)
    (hlo : 0 < lo) (hband : lo < hi) (C : ℝ≥0)
    (hLip : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4))) :
    ∃ b : ℝ, ∀ y ∈ Ioo lo hi, y*FirstBandProfile.density R lo y ≤ b*(y-lo) := by
  let g := fun y : ℝ =>
    (Real.sqrt y*Real.sqrt (y-lo)/(8*y))*FirstBandProfile.average R (y-lo)
  have hAvg := (FirstBandProfile.average_lipschitz R hR (hi-lo) C hLip).continuousOn
  have hA : ContinuousOn (fun y : ℝ => FirstBandProfile.average R (y-lo)) (Icc lo hi) :=
    hAvg.comp (continuous_id.sub continuous_const).continuousOn
      (fun y hy => ⟨sub_nonneg.mpr hy.1,sub_le_sub_right hy.2 _⟩)
  have hNum : Continuous (fun y : ℝ => Real.sqrt y*Real.sqrt (y-lo)) := by fun_prop
  have hDen : Continuous (fun y : ℝ => 8*y) := by fun_prop
  have hD (y : ℝ) (hy : y ∈ Icc lo hi) : 8*y ≠ 0 :=
    mul_ne_zero (by norm_num) (hlo.trans_le hy.1).ne'
  have hG : ContinuousOn g (Icc lo hi) :=
    (hNum.continuousOn.div hDen.continuousOn hD).mul hA
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hband.le) hG
  refine ⟨g z,fun y hy => ?_⟩
  have he : y*FirstBandProfile.density R lo y = g y*(y-lo) := by
    have hv : y ≠ 0 := (hlo.trans hy.1).ne'
    unfold FirstBandProfile.density FirstBandProfile.weight g
    field_simp [hv]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hz (Ioo_subset_Icc_self hy)) (sub_nonneg.mpr hy.1.le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_lowest_support (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    ∀ᵐ s ∂(mixedExposureShearMeasure S x a b δ hx hd hg).mu, 4*lowest S x < s := by
  apply actual_clamped_support_from_pair_edges
  intro p hp₁ hp₂ hc i j
  let c := x+p.1+p.2
  have hxc : x ≤ c := by unfold c; linarith [hp₁.1,hp₂.1]
  have h₀ : 0 < lowest S x := by
    rw [lowest_eq S x hx]
    exact (loadedPort S x hx).positive _
  have hm (k : ι) : Real.sqrt (lowest S x) ≤ loadedPairMass S c hc k := by
    apply Real.sqrt_le_sqrt
    exact (lowest_monotone S hx hxc).trans
      ((lowest_eq S c hc).le.trans (firstIndex_min S c hc k))
  have hS : (Real.sqrt (lowest S x)+Real.sqrt (lowest S x))^2 = 4*lowest S x := by
    nlinarith [Real.sq_sqrt h₀.le]
  rw [← hS]
  exact pow_le_pow_left₀ (by positivity) (add_le_add (hm i) (hm j)) 2

/-- The only input beyond the literal measured law is its actually
derived local 11 Abel representative. The released measure has the
same full retarded transform and no atom at the lower threshold. -/
theorem actual_opening_no_atom (S : SpectralPort ι)
    (M x a b δ hi : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (R : ℝ → ℝ) (hR : Measurable R) (C : ℝ≥0) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let F := MixedInverse.physicalInertia P M
    let lo := 4*lowest S x
    lo < hi → LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)) →
    spectralDensity P =ᵐ[volume.restrict (Ioo lo hi)] FirstBandProfile.density R lo →
    ∃ N : Measure ℝ, (∀ᵐ y ∂N, 4*δ ≤ y) ∧
      (∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
        (clampedComplex P M z)⁻¹ = ((F:ℂ)*z)⁻¹+∫ y, ((y:ℂ)+z)⁻¹ ∂N) ∧ N {lo} = 0 := by
  intro P F lo hBand hLip hRep
  have h0 : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
  have hLo : 0 < lo := by unfold lo; positivity
  obtain ⟨bnd,hBound⟩ := profile_weight_upper R hR lo hi hLo hBand C hLip
  apply actual_lowest_edge_no_atom S M x a b δ lo hM hx ha hb hd hg hLo
  · exact (actual_lowest_support S x a b δ hx hd hg).mono fun _ h => h.le
  · refine ⟨hi-lo,sub_pos.mpr hBand,bnd,?_⟩
    rw [show lo+(hi-lo)=hi by ring]
    filter_upwards [hRep,ae_restrict_mem (μ := volume) (s := Ioo lo hi) measurableSet_Ioo] with y hy hm
    rw [hy]
    exact hBound y hm

#print axioms profile_weight_upper
#print axioms actual_lowest_support
#print axioms actual_opening_no_atom

end
end SAQG.Release.FirstBandOpeningBound
