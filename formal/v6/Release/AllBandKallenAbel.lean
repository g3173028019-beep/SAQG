import Release.AllBandPhysicalDensity
import Release.PairAbelCoordinates

/-! Exact all-energy Abel representation of the physical *weighted*
clamped density. Each ordered Källén pair has its own actual threshold
coordinate and inverse, on the same measured rectangle. -/
namespace SAQG.Release.AllBandKallenAbel
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Release.MeasuredAllTimelike SAQG.Release.AllBandExposure
open SAQG.Release.AllBandPhysicalDensity SAQG.Release.MeasuredPairThresholds
open SAQG.Release.AbelTransport MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))

private theorem weighted_pair_change (ij : ι×ι) (x a b s t : ℝ)
    (hx : 0 ≤ x) (hs : 0 < s) (ht : t ∈ Ioo (0:ℝ) (a+b)) :
    ENNReal.ofReal s*(ENNReal.ofReal (exposureProfile a b t) *
        physicalBranchDensity S hv hd ij (x+t) s) =
      ENNReal.ofReal (loadNumerator S hv hd ij x a b t)*
        transversalKernel S hv hd ij x a b s (loadThreshold S hv hd ij x t) := by
  let c := x+t
  let y := loadThreshold S hv hd ij x t
  let z := minusEdge S hv hd ij c
  let w := projector S hv hd ij.1 c*projector S hv hd ij.2 c
  let p := exposureProfile a b t
  have hc : 0 ≤ c := add_nonneg hx ht.1.le
  have hp : 0 ≤ p := exposureProfile_nonneg a b t
  have hw : 0 ≤ w := mul_nonneg (projector_pos S hv hd _ c hc).le
    (projector_pos S hv hd _ c hc).le
  have hD : 0 < y-z := pair_edges_separated S hv hd ij hc
  have hInv : Function.invFunOn (loadThreshold S hv hd ij x) (Icc 0 (a+b))
      (loadThreshold S hv hd ij x t) = t :=
    (loadThreshold_strict S hv hd ij x (a+b) hx).injOn.leftInvOn_invFunOn
      (Ioo_subset_Icc_self ht)
  unfold transversalKernel
  rw [hInv]
  change ENNReal.ofReal s*(ENNReal.ofReal p *
    (ENNReal.ofReal w * (if y<s then
      2*oneBranchPairDensity (mass S hv hd ij.1 c) (mass S hv hd ij.2 c) 1 s
      else 0))) =
     ENNReal.ofReal (2*p*w) * (if y<s then ENNReal.ofReal
      ((Real.sqrt (s-y))⁻¹*(Real.sqrt (s-z))⁻¹) else 0)
  by_cases hcut : y < s
  · rw [ite_eq_left hcut,ite_eq_left hcut]
    have h₂ : 0 < s-z := by linarith
    have h₁ : 0 < s-y := sub_pos.mpr hcut
    have he : pairDiscriminant (mass S hv hd ij.1 c) (mass S hv hd ij.2 c) s =
        (s-y)*(s-z) := rfl
    have h2' : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [oneBranchPairDensity,he,Real.sqrt_mul h₁.le,h2']
    simp only [← ENNReal.ofReal_mul hs.le,← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hw,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (show 0 ≤ 2*p*w by positivity)]
    congr 1
    field_simp [hs.ne',(Real.sqrt_pos.mpr h₁).ne',(Real.sqrt_pos.mpr h₂).ne']
  · simp [hcut]

/-- Each true ordered branch pair has its own exact Abel integral, with
the real transverse factor retaining its unequal masses. Summing gives
the actual weighted clamped response at every positive probe energy. -/
theorem actual_weighted_abel_ennreal (x a b s : ℝ) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ENNReal.ofReal s*actualClampedDensityENNReal S x a b s =
      ∑ ij : ι×ι, ∫⁻ y in Ioo
          (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)),
        ENNReal.ofReal (pairOpening S hv hd ij x a b y) *
          transversalKernel S hv hd ij x a b s y := by
  rw [actual_density_all_branches S hv hd x a b s hx,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  let e := fun t => ENNReal.ofReal (exposureProfile a b t)*
    physicalBranchDensity S hv hd ij (x+t) s
  have hR : (∫⁻ t, e t) = ∫⁻ t in Ioo (0:ℝ) (a+b), e t := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioo (0:ℝ) (a+b)
    · rw [indicator_of_mem ht]
    · have hO : t ≤ 0 ∨ a+b ≤ t := by
        simp only [mem_Ioo,not_and_or,not_lt] at ht
        exact ht
      rw [indicator_of_notMem ht]
      simp [e,exposureProfile_boundary a b t hO]
  change ENNReal.ofReal s*(∫⁻ t, e t) = _
  rw [hR,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ t in Ioo (0:ℝ) (a+b), ENNReal.ofReal (loadNumerator S hv hd ij x a b t)*
          transversalKernel S hv hd ij x a b s (loadThreshold S hv hd ij x t) := by
      apply lintegral_congr_ae
      exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
        weighted_pair_change S hv hd ij x a b s t hx hs ht
    _ = _ := by
      apply monotone_opening_change _ _ _ _ (by linarith)
        (loadThreshold_cont S hv hd ij x _ hx) (loadThreshold_strict S hv hd ij x _ hx)
      · intro t ht
        exact (pair_edge_hasDerivAt S hv hd ij (show 0 < x+t by linarith [ht.1])).comp t
          ((hasDerivAt_id t).const_add x) |>.congr_deriv (mul_one _)
      · intro t ht
        exact pair_edge_slope_pos S hv hd ij (add_nonneg hx ht.1.le)

#print axioms actual_weighted_abel_ennreal

end
end SAQG.Release.AllBandKallenAbel
