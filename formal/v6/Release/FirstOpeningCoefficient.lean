import Release.FirstBandRelease

/-! Normalization of the first-window physical optical representative
at the removable edge, separately from the real boundary value of K. -/
namespace SAQG.Release.FirstOpeningCoefficient
open SAQG.Full.Dynamics
open Set Filter MeasureTheory
open scoped NNReal Topology
noncomputable section
set_option maxHeartbeats 550000

/-- The exact first-band Abel representative gives the physical clamped
absorption coefficient M√lo/(96π) for excess energy squared h. -/
theorem first_profile_absorption_edge (R p : ℝ → ℝ) (lo hi M : ℝ)
    (hLo : 0 < lo) (hBand : lo < hi) (hRm : Measurable R) (hR0 : R 0 = 1)
    (C : ℝ≥0) (hLips : LipschitzOnWith C R (Icc (0:ℝ) ((hi-lo)/4)))
    (hpEq : ∀ y ∈ Ioo lo hi, p y = FirstBandProfile.density R lo y) :
    Tendsto (fun h : ℝ => clampedPairAbsorption p M (lo+h)/(h*Real.sqrt h))
      (𝓝[>] (0:ℝ)) (𝓝 (M*Real.sqrt lo/(96*Real.pi))) := by
  have hp : 0 < (hi-lo)/4 := div_pos (sub_pos.mpr hBand) (by norm_num)
  have hFilter : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc (0:ℝ) ((hi-lo)/4)] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsGT hp) Ioo_subset_Icc_self))
  have hCont : Tendsto R (𝓝[Icc (0:ℝ) ((hi-lo)/4)] 0) (𝓝 (R 0)) :=
    hLips.continuousOn 0 ⟨le_rfl,hp.le⟩
  have hRatLim : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [← hR0]
    exact hCont.mono_left hFilter
  have hAsympt := Threshold.loaded_cut_edge_limit R lo M hRm hRatLim
  apply hAsympt.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hBand)] with d hd
  have hs : lo+d ∈ Ioo lo hi := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hN := FirstBandProfile.density_normalization R lo M (lo+d) hLo hs.1
  unfold clampedPairAbsorption
  rw [hpEq _ hs,hN,show lo+d-lo=d by ring]

#print axioms first_profile_absorption_edge

end
end SAQG.Release.FirstOpeningCoefficient
