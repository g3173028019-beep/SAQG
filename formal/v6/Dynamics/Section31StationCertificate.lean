import Dynamics.Section31StationPoleTrace
import Dynamics.Section31ActualStationCompliance
import Dynamics.Section31ActualSpectralSum

/-! Original §31.5, `three:rectangle` and `three:finite`: one measured
port and body, three genuine four-preparation cuts, common normalization.
Only the isolated closed rectangle is assigned the first comparison
window. Each preparation keeps its actual entire support. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedChart
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1450000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def stationPoleEnhancement (S : SpectralPort ι) (B : BaseFirstTwo S) (s c : ℝ) : ℝ :=
  1-(s-4*lowest S c)*stationChartCurvatureAt S B c/(2*(actualMatterSlope S B c)^2)

/-- The analytic slope curvature used in the rectangle theorem is
exactly the measured sum of higher loaded spectral modes. -/
theorem original_station_chart_curvature_matches_spectrum (S : SpectralPort ι) (B : BaseFirstTwo S)
    (c : ℝ) (C : 0<c) (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    stationChartCurvatureAt S B c=measuredCurvatureSum S c C.le := by
  have H := (actual_rank_one_matter_curvature S B c C hv hDist).2.1.deriv
  have J := (actual_matter_spectral_sum_interior S B c C hv hDist).1.deriv
  exact H.symm.trans J

theorem original_station_pole_weighted_integrand (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M s c : ℝ) (M0 : 0<M) (s0 : 0<s) (c0 : 0≤c) (W : 4*lowest S c<s)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    stationPoleCoefficient S B M s c=
      stationPairCoefficient S B M s c*stationPoleEnhancement S B s c := by
  let m := lowest S c
  let r := actualMatterSlope S B c
  let k := stationChartCurvatureAt S B c
  let v := matterVelocity s m
  have Q := actual_first_chart_data S B c c0 hv hDist
  have r0 : 0<r := inv_pos.2 Q.2.2.2.1
  have k0 : k<0 := mul_neg_of_neg_of_pos (neg_lt_zero.2 Q.2.2.2.2) (pow_pos r0 3)
  have v0 : 0<v := matterVelocity_pos s m s0 W
  have v2 : v^2=1-4*m/s :=
    Real.sq_sqrt (sub_nonneg.2 ((div_le_iff₀ s0).2 (by simpa using W.le)))
  have N := second_load_response_exact_normalization s M m r k v W M0 r0 v0 v2 s0 k0
  let K := 8*Real.pi*v/(M*r^2)
  have K0 : 0<K := by unfold K; positivity
  have E : K*stationPairCoefficient S B M s c=1 := N.1
  have J : K*stationPoleCoefficient S B M s c=stationPoleEnhancement S B s c := N.2.1
  apply mul_left_cancel₀ K0.ne'
  rw [J,←mul_assoc,E,one_mul]

/-- All three original four-cut normalized measurements on the same
physical preparation. The shifted-pole reading also equals the literal
positive pair-weighted average of the measured local enhancement. -/
theorem original_three_station_cuts_same_measured_rectangle
    (S : SpectralPort ι) (B : BaseFirstTwo S) (M x s δ a₀ a₁ b₀ b₁ : ℝ)
    (M0 : 0<M) (hx : 0≤x) (hs : 0<s) (hd : 0<δ) (hg : ∀ i,δ≤S.mass i^2)
    (A₀ : 0≤a₀) (B₀ : 0≤b₀) (A : a₀<a₁) (L : b₀<b₁)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S))
    (W : ∀ q∈Icc a₀ a₁ ×ˢ Icc b₀ b₁,actualStationFirstWindow S B x s q) :
    let R := isolatedStationArea a₀ a₁ b₀ b₁
    let g := fun q : ℝ×ℝ=>stationPairCoefficient S B M s (x+q.1+q.2)
    let w := ∫ q in R,g q ∂(volume.prod volume)
    let Dν := stationDifference
      (fun a b=>M/(8*Real.pi)*stationActualComplianceCut S x s δ hd hg a b) a₀ a₁ b₀ b₁
    let Dpair := stationDifference (stationActualPairCut S M x s) a₀ a₁ b₀ b₁
    let Dpole := stationDifference (stationActualPoleCut S M x s hx) a₀ a₁ b₀ b₁
    0<w ∧ Dν/w=0 ∧ Dpair/w=1 ∧ 1<Dpole/w ∧
      Dpole/w=(∫ q in R,g q*stationPoleEnhancement S B s (x+q.1+q.2) ∂(volume.prod volume))/w := by
  intro R g w Dν Dpair Dpole
  let μ : Measure (ℝ×ℝ) := volume.prod volume
  let f := fun q : ℝ×ℝ=>stationPoleCoefficient S B M s (x+q.1+q.2)
  have WR (q : ℝ×ℝ) (Q : q∈R) : actualStationFirstWindow S B x s q :=
    W q ⟨Ioc_subset_Icc_self Q.1,Ioc_subset_Icc_self Q.2⟩
  obtain ⟨Ig,hPair⟩ := original_four_station_cut_pair_integral S B x s M a₀ a₁ b₀ b₁ hx hs
    A₀ B₀ A L hv hDist WR
  obtain ⟨If,hPole⟩ := original_four_station_cut_pole_integral S B x s M a₀ a₁ b₀ b₁ hx hs
    A₀ B₀ A L hv hDist W
  have I_g : IntegrableOn g R μ := Ig
  have I_f : IntegrableOn f R μ := If
  have Epair : Dpair=w := hPair
  have Epole : Dpole=∫ q in R,f q ∂μ := hPole
  have Eν : Dν=0 := actual_four_station_compliance_cut_zero S B M x s δ a₀ a₁ b₀ b₁ hd hg hs
    A₀ B₀ A L WR
  have Z (q : ℝ×ℝ) (Q : q∈R) : 0<g q ∧ g q<f q := by
    obtain ⟨hc,hL,_⟩ := WR q Q
    exact original_station_pole_coefficient_strict S B M s (x+q.1+q.2) M0 hs hc hL hv hDist
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have Rpos : 0<μ R := by
    unfold μ R isolatedStationArea
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 A)).ne'
      (ENNReal.ofReal_pos.2 (sub_pos.2 L)).ne'
  have w0 : 0<w := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ I_g).2
    · exact Rpos.trans_le (measure_mono (fun q Q=>⟨(Z q Q).1.ne',Q⟩))
    · filter_upwards [ae_restrict_mem (μ:=μ) hR] with q Q
      exact (Z q Q).1.le
  have hEx := actual_rectangle_normalized_strict_excess f g a₀ a₁ b₀ b₁ A L I_f I_g Z
  have hAvg : (∫ q in R,f q ∂μ)=
      ∫ q in R,g q*stationPoleEnhancement S B s (x+q.1+q.2) ∂μ := by
    apply setIntegral_congr_fun hR
    intro q Q
    obtain ⟨hc,hL,_⟩ := WR q Q
    exact original_station_pole_weighted_integrand S B M s (x+q.1+q.2) M0 hs hc hL hv hDist
  refine ⟨w0,by rw [Eν,zero_div],by rw [Epair,div_self w0.ne'],?_ ,?_⟩
  · rw [Epole]
    exact hEx
  · rw [Epole,hAvg]

#print axioms original_station_chart_curvature_matches_spectrum
#print axioms original_station_pole_weighted_integrand
#print axioms original_three_station_cuts_same_measured_rectangle
end
end SAQG.Full.Dynamics.Section31
