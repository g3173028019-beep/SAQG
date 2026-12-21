import Dynamics.MovingShearFirstOptical
import Dynamics.MovingShearEdgeJet

/-! §30 (pw:edge): the exact first nonconstant term of the measured
pair/pole optical contrast, with a Lebesgue integral remainder bound. -/
namespace SAQG.Full.Dynamics.MovingShearEdgeOptical
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Full.Dynamics.LowestLoadedRatio SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearEdgeJet SAQG.Full.Dynamics.MovingShearFirstOptical
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Release.MeasuredFirstBranch
open SAQG.Release.Threshold SAQG.Release.FirstBandProfile
open Set Filter MeasureTheory Asymptotics
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1250000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem local_beta_error (E : ℝ → ℝ) (hE : Measurable E) (hC : ContinuousAt E 0)
    (L : ℝ) :
    (fun d : ℝ => (3/4)*(∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*
        (1+L*(d*ξ/4)+(d*ξ/4)^2*E (d*ξ/4))) - (1+L*d/5))
      =O[𝓝[>] (0:ℝ)] (fun d => d^2) := by
  have H := Metric.continuousAt_iff.mp hC 1 zero_lt_one
  obtain ⟨r,hr,hB⟩ := H
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let C := ‖E 0‖+1
  have hC₀ : 0 ≤ C := by unfold C; positivity
  have hSupp : ∀ᵐ ξ ∂μ, ξ ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hBm : Measurable betaWeight := by unfold betaWeight; fun_prop
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with d hd
  let F := fun ξ : ℝ => betaWeight ξ*(d*ξ/4)^2*E (d*ξ/4)
  let G := fun ξ : ℝ => betaWeight ξ*(1+L*(d*ξ/4))
  have hd₀ : 0 < d := hd.1
  have hG : Integrable G μ := by
    have he : G=betaWeight + (fun ξ : ℝ => (L*d/4)*(ξ*betaWeight ξ)) := by
      funext ξ
      change G ξ=betaWeight ξ+(L*d/4)*(ξ*betaWeight ξ)
      unfold G; ring
    rw [he]
    exact beta_weight_integrable.add (original_weighted_beta_integrable.const_mul (L*d/4))
  have hb : ∀ᵐ ξ ∂μ, ‖F ξ‖≤(C*d^2)*betaWeight ξ := by
    filter_upwards [hSupp] with ξ hξ
    have hβ : 0 ≤ betaWeight ξ := div_nonneg hξ.1.le (Real.sqrt_nonneg _)
    have hs : 0≤d*ξ/4 := div_nonneg (mul_nonneg hd.1.le hξ.1.le) (by norm_num)
    have hv : d*ξ/4≤d := by linarith [mul_le_mul_of_nonneg_left hξ.2.le hd.1.le]
    have hh : dist (d*ξ/4) (0:ℝ) < r := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hs]; exact hv.trans_lt hd.2
    have hnorm : ‖E (d*ξ/4)‖≤C := by
      have he := hB hh
      rw [dist_eq_norm] at he
      calc
        _ = ‖(E (d*ξ/4)-E 0)+E 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖E (d*ξ/4)-E 0‖+‖E 0‖ := norm_add_le _ _
        _ ≤ C := by unfold C; linarith
    have hp := pow_le_pow_left₀ hs hv 2
    rw [show ‖F ξ‖ = betaWeight ξ*(d*ξ/4)^2*‖E (d*ξ/4)‖ from by
      unfold F; rw [norm_mul,norm_mul,Real.norm_of_nonneg hβ,Real.norm_of_nonneg (sq_nonneg _)]]
    calc
      _ ≤ betaWeight ξ*(d*ξ/4)^2*C :=
        mul_le_mul_of_nonneg_left hnorm (mul_nonneg hβ (sq_nonneg _))
      _ ≤ betaWeight ξ*(d^2)*C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hβ) hC₀
      _ = _ := by ring
  have hF : Integrable F μ := by
    have hfm : Measurable F := by unfold F; fun_prop
    exact (beta_weight_integrable.const_mul (C*d^2)).mono' hfm.aestronglyMeasurable hb
  have hGcal : (3/4:ℝ)*(∫ ξ, G ξ ∂μ) = 1+L*d/5 := by
    have he (ξ : ℝ) : G ξ=betaWeight ξ+(L*d/4)*(ξ*betaWeight ξ) := by unfold G; ring
    simp_rw [he]
    rw [integral_add beta_weight_integrable (original_weighted_beta_integrable.const_mul _),
      integral_const_mul]
    change (3/4:ℝ)*((∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ)+
      (L*d/4)*(∫ ξ in Ioo (0:ℝ) 1, ξ*betaWeight ξ))=_
    rw [beta_weight_mass,original_beta_first_moment]
    ring
  have hsum (ξ : ℝ) : betaWeight ξ*(1+L*(d*ξ/4)+(d*ξ/4)^2*E (d*ξ/4)) = G ξ+F ξ := by
    unfold G F; ring
  simp_rw [hsum]
  change ‖(3/4:ℝ)*(∫ ξ, G ξ+F ξ ∂μ)-(1+L*d/5)‖ ≤ C*‖d^2‖
  rw [integral_add hG hF, ← hGcal,show (3/4:ℝ)*((∫ ξ, G ξ ∂μ)+(∫ ξ, F ξ ∂μ))-
    (3/4)*(∫ ξ, G ξ ∂μ)=(3/4)*(∫ ξ, F ξ ∂μ) by ring]
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : 0≤(3/4:ℝ)),Real.norm_of_nonneg (sq_nonneg d)]
  have ht : ‖∫ ξ, F ξ ∂μ‖ ≤ (C*d^2)*(4/3) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have HH := integral_mono_ae hF.norm (beta_weight_integrable.const_mul (C*d^2)) hb
    rwa [integral_const_mul,show (∫ ξ, betaWeight ξ ∂μ)=4/3 from beta_weight_mass] at HH
  nlinarith

/-- The displayed q′/(10q²) is the actual centred projector derivative,
not a new edge coefficient fitted to the first-window optical density. -/
theorem original_moving_optical_edge_jet (S : SpectralPort ι) (B : BaseFirstTwo S)
    (M x a b η : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hη : 0 < η) (hg : ∀ i, η ≤ S.mass i^2) (hv : ∀ i, 0 < S.w i)
    (hDist : Function.Injective (baseGap S)) :
    let lo := edge S x
    let hi := window S B x a b hx
    let Q := mixedExposureShearMeasure S x a b η hx hη hg
    let R := fun h => regularRatio S B.first (lowest S x+h) (lowest S x)
    let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
    let q := chartWeight S B x
    let q' := -2*q*higherReturn S x hx 0
    HasDerivWithinAt (chartWeight S B) q' (Ici x) x ∧ q'<0 ∧
    (fun d : ℝ => clampedPairAbsorption p M (lo+d)/
        poleTraceDensity S M x a b hx ha.le hb.le (lo+d)-(1+(q'/(10*q^2))*d))
      =O[𝓝[>] (0:ℝ)] (fun d => d^2) := by
  intro lo hi Q R p q q'
  obtain ⟨hQ,hQneg⟩ := original_lowest_projector_curvature S B x hx hv hDist
  refine ⟨hQ,hQneg,?_⟩
  have hW : lo<hi := physical_first_window_nonempty S B x a b hx ha hb hv hDist
  let E := edgeError S B x hx
  have hE : Measurable E := by
    unfold E edgeError MovingShearEdgeJet.crossReturn higherReturn higherReturnSlope
    fun_prop
  let L := -(higherReturn S x hx 0/q)
  have hT := local_beta_error E hE (actual_contact_error_continuous S B x hx hv hDist) L
  have hR : L/5=q'/(10*q^2) := by
    unfold L q'
    field_simp [(actual_first_projector_pos S B x hx hv hDist).ne']
    ring
  have hW' := (original_physical_optical_ratio S B M x a b η hM hx ha hb hη hg hv hDist).2
  apply hT.congr' _ (.of_forall fun _ => rfl)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hW)] with d hd
  have hs : lo+d ∈ Ioo lo hi := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have hEq := hW' (lo+d) hs
  change clampedPairAbsorption p M (lo+d)/poleTraceDensity S M x a b hx ha.le hb.le (lo+d) = _ at hEq
  rw [hEq,show lo+d-lo=d by ring]
  rw [show L*d/5=(q'/(10*q^2))*d by linear_combination d*hR]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioo
  intro ξ hξ
  have hh : d*ξ/4 < gapAt S B x hx := by
    have hBefore := hs.2.le.trans (original_window_below_other_poles S B x a b hx)
    have hlt : d*ξ/4 < d/4 := by linarith [mul_lt_mul_of_pos_left hξ.2 hd.1]
    unfold gapAt lo edge at *
    linarith
  change betaWeight ξ*(1+L*(d*ξ/4)+(d*ξ/4)^2*E (d*ξ/4)) =
    betaWeight ξ*centredRatio S B x hx (d*ξ/4)
  rw [actual_contact_ratio_exact_second_remainder S B x hx hv hDist hh]
  unfold L E
  ring

#print axioms original_moving_optical_edge_jet
end
end SAQG.Full.Dynamics.MovingShearEdgeOptical
