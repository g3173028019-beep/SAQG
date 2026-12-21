import Dynamics.Section31StationMeasuredPair
import Dynamics.Section31StationRectangle
import Release.MeasuredFirstBranch
import Release.MeasuredFullOptical

/-! Original four-preparation station rectangle for the actual held pair.
Finiteness is obtained for the largest preparation with its entire cut;
only then is the isolated rectangle restricted to its first branch. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Release.MeasuredFirstBranch SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredFullOptical
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1450000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def stationActualPairCut (S : SpectralPort ι) (M x s a b : ℝ) : ℝ :=
  clampedPairAbsorption (clampedRepresentative S x a b) M s

def actualStationFirstWindow (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x s : ℝ) (p : ℝ×ℝ) : Prop :=
  let c := x+p.1+p.2
  ∃ h : 0≤c, 4*lowest S c<s ∧
    s<min (4*((S.T 0)⁻¹+c))
      ((Real.sqrt (lowest S c)+Real.sqrt ((loadedPort S c h).mass (secondIndex S B c h)))^2)

private theorem exposure_stationArea_eq (a b : ℝ) :
    exposureMeasure a b=(volume.prod volume).restrict (stationArea a b) := by
  unfold exposureMeasure stationArea
  rw [Measure.prod_restrict]

/-- Exact measured four-cut pair subtraction, using the original
physical spectral measure for each entire run before cancellation. -/
theorem original_four_station_cut_pair_integral
    (S : SpectralPort ι) (B : BaseFirstTwo S) (x s M a₀ a₁ b₀ b₁ : ℝ)
    (hx : 0≤x) (hs : 0<s) (A₀ : 0≤a₀) (B₀ : 0≤b₀) (A : a₀<a₁) (L : b₀<b₁)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : ∀ q∈isolatedStationArea a₀ a₁ b₀ b₁,actualStationFirstWindow S B x s q) :
    let f := fun q : ℝ×ℝ =>
      let c := x+q.1+q.2
      M*((chartSlope S B.first (lowest S c))⁻¹)^2/(8*Real.pi*Real.sqrt (1-4*lowest S c/s))
    IntegrableOn f (isolatedStationArea a₀ a₁ b₀ b₁) (volume.prod volume) ∧
      stationDifference (stationActualPairCut S M x s) a₀ a₁ b₀ b₁=
        ∫ q in isolatedStationArea a₀ a₁ b₀ b₁,f q ∂(volume.prod volume) := by
  intro f
  let ρ := fun q : ℝ×ℝ=>stationAllPairDensity S (x+q.1+q.2) s
  let K := 2*Real.pi*(M/(32*Real.pi^2))*s^2
  let F := fun q=>K*(ρ q).toReal
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  have hReg := SAQG.Release.MeasuredFullOptical.actual_measured_weighted_regular S x a₁ b₁ hx
    (A₀.trans_lt A) (B₀.trans_lt L) hv hDist
  have hF : actualClampedDensityENNReal S x a₁ b₁ s<∞ :=
    (hReg s s hs).1 s ⟨le_rfl,le_rfl⟩
  have Hbig : (∫⁻ q,ρ q ∂exposureMeasure a₁ b₁)<∞ := by
    rw [←original_station_full_preparation_is_per_load_integral S x a₁ b₁ s hx]
    exact hF
  have I : IntegrableOn F (stationArea a₁ b₁) μ := by
    change Integrable F ((volume.prod volume).restrict (stationArea a₁ b₁))
    rw [←exposure_stationArea_eq]
    exact (integrable_toReal_of_lintegral_ne_top
      (original_station_per_load_aemeasurable S x a₁ b₁ s hx) Hbig.ne).const_mul K
  have edges (a b : ℝ) (ha : a≤a₁) (hb : b≤b₁) :
      stationActualPairCut S M x s a b=stationExposureIntegral F a b := by
    have Hμ : exposureMeasure a b≤exposureMeasure a₁ b₁ := by
      rw [exposure_stationArea_eq,exposure_stationArea_eq]
      exact Measure.restrict_mono_set _ (Set.prod_mono (Ioc_subset_Ioc_right ha) (Ioc_subset_Ioc_right hb))
    have Hf : (∫⁻ q,ρ q ∂exposureMeasure a b)<∞ :=
      (lintegral_mono' Hμ le_rfl).trans_lt Hbig
    have Hm := original_station_per_load_aemeasurable S x a b s hx
    have Hreal := integral_toReal Hm (ae_lt_top' Hm Hf.ne)
    unfold stationActualPairCut clampedPairAbsorption clampedRepresentative stationExposureIntegral
    change K*(actualClampedDensityENNReal S x a b s).toReal=
      ∫ q in stationArea a b,K*(ρ q).toReal ∂(volume.prod volume)
    rw [←exposure_stationArea_eq,integral_const_mul,Hreal,
      original_station_full_preparation_is_per_load_integral S x a b s hx]
  have E : EqOn F f (isolatedStationArea a₀ a₁ b₀ b₁) := by
    intro q Q
    obtain ⟨hc,Hlo,Hhi⟩ := W q Q
    let c := x+q.1+q.2
    let j₂ := secondIndex S B c hc
    have E₂ := (secondIndex_spec S B c hc).2
    have Hupper : s<(Real.sqrt (lowest S c)+Real.sqrt ((loadedPort S c hc).mass j₂))^2 :=
      Hhi.trans_le (min_le_right _ _)
    exact original_station_optical_pair_as_chart_weight S B c s M hc j₂ E₂ Hlo Hupper hv hDist
  have SUB : isolatedStationArea a₀ a₁ b₀ b₁⊆stationArea a₁ b₁ :=
    Set.prod_mono (fun _ T=>⟨A₀.trans_lt T.1,T.2⟩) (fun _ T=>⟨B₀.trans_lt T.1,T.2⟩)
  have LR := actual_station_difference_localizes_rectangle F a₀ a₁ b₀ b₁ A₀ B₀ A L I
  have ms : MeasurableSet (isolatedStationArea a₀ a₁ b₀ b₁) := measurableSet_Ioc.prod measurableSet_Ioc
  refine ⟨(I.mono_set SUB).congr_fun E ms,?_⟩
  have Z : stationDifference (stationActualPairCut S M x s) a₀ a₁ b₀ b₁=
      stationDifference (stationExposureIntegral F) a₀ a₁ b₀ b₁ := by
    unfold stationDifference
    rw [edges a₁ b₁ le_rfl le_rfl,edges a₀ b₀ A.le L.le,edges a₁ b₀ le_rfl L.le,
      edges a₀ b₁ A.le le_rfl]
  rw [Z,LR]
  exact setIntegral_congr_fun ms E

#print axioms original_four_station_cut_pair_integral
end
end SAQG.Full.Dynamics.Section31
