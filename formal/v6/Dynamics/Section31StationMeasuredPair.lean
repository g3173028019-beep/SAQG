import Release.MeasuredAllTimelike
import Dynamics.LowestLoadedChart

/-! Original §31 station rectangle: identify the genuine all-energy measured
sampling at each held load, before any restriction to the first pair band.
Only the interior of the isolated rectangle excludes the other channels. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Release.MeasuredAllTimelike SAQG.Release.MeasuredTimelike
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def stationPhysicalSampler (S : SpectralPort ι) (x a b : ℝ) : Kernel (ℝ×ℝ) ResolvedPair :=
  (pairSamplingKernel S (max 0 (x+a+b))).comap
    (clippedLoad x (max 0 (x+a+b)) (le_max_left _ _))
    (clippedLoad_measurable x (max 0 (x+a+b)) (le_max_left _ _))

/-- The full actual DS density at a single held load: all original
ordered constituent pairs, not a fitted single-gap density. -/
def stationAllPairDensity (S : SpectralPort ι) (c s : ℝ) : ℝ≥0∞ :=
  if H : 0≤c then
    ∑ ij : ι×ι, ENNReal.ofReal (loadedPairWeight S c H ij.1 ij.2) *
      physicalPairDensity s (((loadedPort S c H).mass ij.1,(loadedPort S c H).mass ij.2),0)
  else 0

private theorem physical_pair_density_measurable_fixed (s : ℝ) : Measurable (physicalPairDensity s) :=
  physicalPairDensity_measurable.comp (measurable_const.prodMk measurable_id)

theorem original_station_all_pairs_sampling_at_load
    (S : SpectralPort ι) (x a b s : ℝ) (q : ℝ×ℝ)
    (hu : q.1∈Ioc 0 a) (hv : q.2∈Ioc 0 b) (hc : 0≤x+q.1+q.2) :
    (∫⁻ ξ,physicalPairDensity s ξ ∂stationPhysicalSampler S x a b q) =
      stationAllPairDensity S (x+q.1+q.2) s := by
  let B := max 0 (x+a+b)
  let c := x+q.1+q.2
  have hl : c≤B :=
    (show c≤x+a+b by unfold c; linarith [hu.2,hv.2]).trans (le_max_right _ _)
  have hq : clippedLoad x B (le_max_left _ _) q=(⟨c,hc,hl⟩ : LoadRange B) := by
    apply Subtype.ext
    exact (congrArg (max 0) (min_eq_right hl)).trans (max_eq_right hc)
  unfold stationPhysicalSampler stationAllPairDensity
  rw [Kernel.comap_apply,dite_eq_left hc]
  change (∫⁻ ξ,physicalPairDensity s ξ ∂pairSamplingKernel S B
    (clippedLoad x B (le_max_left _ _) q)) = _
  rw [hq,lintegral_samplingKernel S B _ (physicalPairDensity s) (physical_pair_density_measurable_fixed s)]
  apply Finset.sum_congr rfl
  intro ij _
  congr 1
  have heq (t : ℝ) : physicalPairDensity s (((loadedPort S c hc).mass ij.1,
      (loadedPort S c hc).mass ij.2),t) =
      physicalPairDensity s (((loadedPort S c hc).mass ij.1,
        (loadedPort S c hc).mass ij.2),0) := rfl
  simp_rw [heq,lintegral_const,parameter_probability.measure_univ,mul_one]
  rfl

theorem original_station_full_preparation_is_per_load_integral (S : SpectralPort ι)
    (x a b s : ℝ) (hx : 0≤x) :
    actualClampedDensityENNReal S x a b s=
      ∫⁻ q,stationAllPairDensity S (x+q.1+q.2) s ∂exposureMeasure a b := by
  unfold actualClampedDensityENNReal
  change (∫⁻ ξ,physicalPairDensity s ξ ∂(exposureMeasure a b).bind (stationPhysicalSampler S x a b)) = _
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) (physical_pair_density_measurable_fixed s).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with q hq
  exact original_station_all_pairs_sampling_at_load S x a b s q hq.1 hq.2 (by linarith [hq.1.1,hq.2.1])

theorem original_station_per_load_aemeasurable (S : SpectralPort ι) (x a b s : ℝ) (hx : 0≤x) :
    AEMeasurable (fun q : ℝ×ℝ=>stationAllPairDensity S (x+q.1+q.2) s) (exposureMeasure a b) := by
  have H : Measurable (fun q : ℝ×ℝ=>∫⁻ ξ,physicalPairDensity s ξ ∂stationPhysicalSampler S x a b q) :=
    (physical_pair_density_measurable_fixed s).lintegral_kernel
  apply H.aemeasurable.congr
  filter_upwards [exposure_support_inner a b] with q hq
  exact original_station_all_pairs_sampling_at_load S x a b s q hq.1 hq.2 (by linarith [hq.1.1,hq.2.1])

variable [Nonempty ι]

/-- Inspect the actual spectrum at c, not the one at baseline x.
The certificate j₂ is an index of the measured loaded frame and is
minimal among its genuine nonfirst modes. -/
theorem original_station_only_lowest_pair_density (S : SpectralPort ι) (c s : ℝ)
    (hc : 0≤c) (j₂ : ι)
    (h₂ : ∀ i, i≠firstIndex S c hc → (loadedPort S c hc).mass j₂≤(loadedPort S c hc).mass i)
    (hL : 4*lowest S c<s)
    (hU : s<(Real.sqrt (lowest S c)+Real.sqrt ((loadedPort S c hc).mass j₂))^2) :
    let m := lowest S c
    let q := (loadedPort S c hc).p (firstIndex S c hc)
    stationAllPairDensity S c s=ENNReal.ofReal (2*q^2/(s^2*Real.sqrt (1-4*m/s))) := by
  intro m q
  let P := loadedPort S c hc
  let k := firstIndex S c hc
  have hk : P.mass k=m := (lowest_eq S c hc).symm
  have hm : 0<m := hk ▸ P.positive k
  have hs : 0<s := (by positivity : 0<4*m).trans hL
  have hmin (i : ι) : m≤P.mass i := (lowest_eq S c hc).le.trans (firstIndex_min S c hc i)
  have T (ij : ι×ι) (hij : ij≠(k,k)) :
      s≤(Real.sqrt (P.mass ij.1)+Real.sqrt (P.mass ij.2))^2 := by
    have J : Real.sqrt m+Real.sqrt (P.mass j₂)≤
        Real.sqrt (P.mass ij.1)+Real.sqrt (P.mass ij.2) := by
      by_cases E : ij.1=k
      · have E' : ij.2≠k := fun F=>hij (Prod.ext E F)
        exact add_le_add (Real.sqrt_le_sqrt (hmin ij.1)) (Real.sqrt_le_sqrt (h₂ _ E'))
      · rw [add_comm (Real.sqrt m)]
        exact add_le_add (Real.sqrt_le_sqrt (h₂ _ E)) (Real.sqrt_le_sqrt (hmin ij.2))
    exact hU.le.trans (pow_le_pow_left₀ (by positivity) J 2)
  unfold stationAllPairDensity
  rw [dite_eq_left hc,Finset.sum_eq_single (k,k)]
  · have q0 : 0≤q := P.p_nonneg k
    have SW : (Real.sqrt m+Real.sqrt m)^2=4*m := by nlinarith [Real.sq_sqrt hm.le]
    have hD : pairDiscriminant (Real.sqrt m) (Real.sqrt m) s=s^2*(1-4*m/s) := by
      unfold pairDiscriminant
      rw [SW,sub_self,zero_pow two_ne_zero,sub_zero]
      field_simp [hs.ne']
    have hroot : Real.sqrt (pairDiscriminant (Real.sqrt m) (Real.sqrt m) s)=
        s*Real.sqrt (1-4*m/s) := by
      rw [hD,Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]
    change ENNReal.ofReal (q*q)*physicalPairDensity s ((P.mass k,P.mass k),0)=_
    rw [hk]
    unfold physicalPairDensity oneBranchPairDensity
    rw [ite_eq_left (SW ▸ hL),hroot,mul_left_comm,← ENNReal.ofReal_mul (mul_nonneg q0 q0)]
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
  · intro ij _ hij
    change ENNReal.ofReal (loadedPairWeight S c hc ij.1 ij.2)*
      physicalPairDensity s ((P.mass ij.1,P.mass ij.2),0)=0
    unfold physicalPairDensity
    rw [ite_eq_right (not_lt_of_ge (T ij hij)),mul_zero]
  · simp

/-- Correct physical optical normalization at a held load in the isolated
window; the formula has both powers of the actual loaded projector. -/
theorem original_station_optical_pair_coefficient (S : SpectralPort ι) (c s M : ℝ)
    (hc : 0≤c) (j₂ : ι)
    (h₂ : ∀ i, i≠firstIndex S c hc → (loadedPort S c hc).mass j₂≤(loadedPort S c hc).mass i)
    (hL : 4*lowest S c<s)
    (hU : s<(Real.sqrt (lowest S c)+Real.sqrt ((loadedPort S c hc).mass j₂))^2) :
    let m := lowest S c
    let q := (loadedPort S c hc).p (firstIndex S c hc)
    (2*Real.pi*(M/(32*Real.pi^2)))*s^2*(stationAllPairDensity S c s).toReal=
      M*q^2/(8*Real.pi*Real.sqrt (1-4*m/s)) := by
  intro m q
  have hm : 0<m := by
    unfold m
    rw [lowest_eq S c hc]
    exact (loadedPort S c hc).positive _
  have hs : 0<s := (by positivity : 0<4*m).trans hL
  have hV : 0<Real.sqrt (1-4*m/s) := by
    apply Real.sqrt_pos.2
    exact sub_pos.2 ((div_lt_iff₀ hs).2 (by simpa using hL))
  have H (u z : ℝ) (U : 0<u) :
      (2*Real.pi*(M/(32*Real.pi^2)))*s^2*(2*z^2/(s^2*u))=M*z^2/(8*Real.pi*u) := by
    field_simp [hs.ne',U.ne',Real.pi_ne_zero]
    ring
  rw [original_station_only_lowest_pair_density S c s hc j₂ h₂ hL hU,
    ENNReal.toReal_ofReal (by positivity)]
  exact H _ q hV

theorem original_station_optical_pair_as_chart_weight (S : SpectralPort ι) (B : BaseFirstTwo S)
    (c s M : ℝ) (hc : 0≤c) (j₂ : ι)
    (h₂ : ∀ i, i≠firstIndex S c hc → (loadedPort S c hc).mass j₂≤(loadedPort S c hc).mass i)
    (hL : 4*lowest S c<s)
    (hU : s<(Real.sqrt (lowest S c)+Real.sqrt ((loadedPort S c hc).mass j₂))^2)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    (2*Real.pi*(M/(32*Real.pi^2)))*s^2*(stationAllPairDensity S c s).toReal=
      M*((chartSlope S B.first (lowest S c))⁻¹)^2/(8*Real.pi*Real.sqrt (1-4*lowest S c/s)) := by
  rw [chart_inverse_slope_weight S B c hc hv hDist]
  exact original_station_optical_pair_coefficient S c s M hc j₂ h₂ hL hU

#print axioms original_station_all_pairs_sampling_at_load
#print axioms original_station_full_preparation_is_per_load_integral
#print axioms original_station_per_load_aemeasurable
#print axioms original_station_only_lowest_pair_density
#print axioms original_station_optical_pair_coefficient
#print axioms original_station_optical_pair_as_chart_weight
end
end SAQG.Full.Dynamics.Section31
