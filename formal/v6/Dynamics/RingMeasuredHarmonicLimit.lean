import Dynamics.RingHarmonicLimit
import Dynamics.RingWindingMomentEnvelope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! Measured finite-body high-harmonic limit of the true two-ordered-pair
image filter. Only the zero image remains. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

def ringEvenImageNull (A B θ l : ℝ) (h w : ℤ) (t : ℝ) : ℝ :=
  (Real.cos ((w:ℝ)*θ)*Real.exp (-ringRadius w l t)) *
    (∫ u in (0:ℝ)..1, windingPairWeight A B t 0 u *
      Real.cos ((((w*h:ℤ):ℝ))*(2*Real.pi)*u))

theorem ring_even_image_null_bound (A B θ l δ : ℝ) (h w : ℤ) (t : ℝ)
    (hδ : 0 < δ) (hA : δ ≤ A) (hB : δ ≤ B) (hl : 0 < l) (ht : 0 < t) :
    ‖ringEvenImageNull A B θ l h w t‖ ≤
      ringHeatEnvelope (pointRingHeat δ δ hδ le_rfl) t *
        windingEnvelope (pointRingHeat δ δ hδ le_rfl) l w := by
  let P := pointRingHeat δ δ hδ le_rfl
  have hI : ‖∫ u in (0:ℝ)..1, windingPairWeight A B t 0 u *
      Real.cos (((w*h:ℤ):ℝ)*(2*Real.pi)*u)‖ ≤ Real.exp (-δ*t) := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (C:=Real.exp (-δ*t))
      (f:=fun u => windingPairWeight A B t 0 u *
        Real.cos (((w*h:ℤ):ℝ)*(2*Real.pi)*u)) (by
      intro u hu
      have hu' : u ∈ Ioc (0:ℝ) 1 := by
        rwa [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hu
      have hm : δ ≤ mixedWindingMass A B u := by
        unfold mixedWindingMass
        nlinarith [mul_nonneg hu'.1.le (sub_nonneg.mpr hB),
          mul_nonneg (sub_nonneg.mpr hu'.2) (sub_nonneg.mpr hA)]
      unfold windingPairWeight
      rw [mul_zero,add_zero,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,
        Real.norm_eq_abs (Real.cos _)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hm)])))
    simpa only [sub_zero,abs_one,mul_one] using H
  unfold ringEvenImageNull
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs (Real.exp _),abs_of_nonneg (Real.exp_pos _).le]
  have hh (q : ℝ) : |Real.cos q| * Real.exp (-ringRadius w l t) ≤ Real.exp (-ringRadius w l t) :=
    mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one q)
  refine (mul_le_mul (hh _) hI (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  have H := ringImageBody_bound P w l l t ht hl (half_lt_self hl)
  rw [mul_comm]
  simpa only [P,pointRingHeat,ringImageBody,Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] using H

set_option maxHeartbeats 1200000 in
theorem ring_measured_even_image_harmonic_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (A B : X → ℝ) (θ l δ : ℝ)
    (hδ : 0 < δ) (hl : 0 < l) (hAm : Measurable A) (hBm : Measurable B)
    (hg : ∀ᵐ q ∂μ, δ ≤ A q ∧ δ ≤ B q) :
    Tendsto (fun h : ℕ => ∑' w : ℤ, ∫ q, ∫ t, ringEvenImageNull (A q) (B q) θ l (h:ℤ) w t
      ∂ringTime ∂μ) atTop (𝓝 (∫ q, ∫ t, ringEvenImageNull (A q) (B q) θ l 0 0 t ∂ringTime ∂μ)) := by
  let P := pointRingHeat δ δ hδ le_rfl
  let E := ringHeatEnvelope P
  let W := windingEnvelope P l
  let C := fun w => (∫ t, E t ∂ringTime)*W w
  let F := fun (h : ℕ) (w : ℤ) (q : X) (t : ℝ) => ringEvenImageNull (A q) (B q) θ l (h:ℤ) w t
  let G := fun (h : ℕ) (w : ℤ) (q : X) => ∫ t, F h w q t ∂ringTime
  let L := fun w : ℤ => if w=0 then ∫ q, G 0 0 q ∂μ else 0
  have hE : Integrable E ringTime := ringHeatEnvelope_int P
  have hW : Summable W := windingEnvelope_summable P l hl
  have hFM (h : ℕ) (w : ℤ) : Measurable (fun qt : X×ℝ => F h w qt.1 qt.2) := by
    have Hb : Measurable (fun r : (X×ℝ)×ℝ =>
        windingPairWeight (A r.1.1) (B r.1.1) r.1.2 0 r.2 *
        Real.cos (((w*(h:ℤ):ℤ):ℝ)*(2*Real.pi)*r.2)) := by
      unfold windingPairWeight mixedWindingMass
      fun_prop
    have H := Hb.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) 1))
    have hI : Measurable (fun qt : X×ℝ => ∫ u in (0:ℝ)..1,
        windingPairWeight (A qt.1) (B qt.1) qt.2 0 u *
          Real.cos (((w*(h:ℤ):ℤ):ℝ)*(2*Real.pi)*u)) := by
      simpa only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using H.measurable
    unfold F ringEvenImageNull ringRadius
    exact (show Measurable (fun qt : X×ℝ =>
      Real.cos ((w:ℝ)*θ)*Real.exp (-(((w:ℝ)*l)^2/(4*qt.2)))) by fun_prop).mul hI
  have hGM (h : ℕ) (w : ℤ) : AEStronglyMeasurable (G h w) μ :=
    (hFM h w).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hFb (h : ℕ) (w : ℤ) (q : X) (hq : δ ≤ A q ∧ δ ≤ B q) (t : ℝ) (ht : 0 < t) :
      ‖F h w q t‖ ≤ E t*W w :=
    ring_even_image_null_bound _ _ _ _ _ _ _ _ hδ hq.1 hq.2 hl ht
  have hGb (h : ℕ) (w : ℤ) (q : X) (hq : δ ≤ A q ∧ δ ≤ B q) :
      ‖G h w q‖ ≤ C w := by
    have hm : AEStronglyMeasurable (F h w q) ringTime :=
      ((hFM h w).comp ((measurable_const (a := q)).prodMk measurable_id)).aestronglyMeasurable
    have hi : Integrable (F h w q) ringTime := (hE.mul_const _).mono' hm
      (ringTime_ae.mono fun t ht => hFb h w q hq t ht)
    refine (norm_integral_le_integral_norm _).trans ?_
    unfold C
    rw [← integral_mul_const]
    exact integral_mono_ae hi.norm (hE.mul_const _)
      (ringTime_ae.mono fun t ht => hFb h w q hq t ht)
  have hlim (w : ℤ) : Tendsto (fun h : ℕ => ∫ q, G h w q ∂μ) atTop (𝓝 (L w)) := by
    by_cases hw : w=0
    · subst w
      have H (h : ℕ) : G h 0 = G 0 0 := by
        funext q
        simp [G,F,ringEvenImageNull]
      simpa [L,H] using tendsto_const_nhds (x := ∫ q, G 0 0 q ∂μ)
    · simp only [L,if_neg hw]
      rw [← integral_zero (α := X) (μ := μ) (G := ℝ)]
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => C w)
      · exact Eventually.of_forall (fun h => hGM h w)
      · exact Eventually.of_forall (fun h => hg.mono fun q hq => hGb h w q hq)
      · exact integrable_const _
      · filter_upwards [hg] with q hq
        rw [← integral_zero (α := ℝ) (μ := ringTime) (G := ℝ)]
        apply tendsto_integral_filter_of_dominated_convergence (fun t => E t*W w)
        · exact Eventually.of_forall (fun h => ((hFM h w).comp
            ((measurable_const (a := q)).prodMk measurable_id)).aestronglyMeasurable)
        · exact Eventually.of_forall (fun h => ringTime_ae.mono fun t ht => hFb h w q hq t ht)
        · exact hE.mul_const _
        · exact Eventually.of_forall (fun t => by
            simpa [F,ringEvenImageNull] using
              (winding_pair_harmonic_integral_limit (A q) (B q) t w hw).const_mul
                (Real.cos ((w:ℝ)*θ)*Real.exp (-ringRadius w l t)))
  have hD : Summable (fun w => (μ.real univ)*C w) := (hW.mul_left _).mul_left _
  have hT := tendsto_tsum_of_dominated_convergence hD hlim (by
    apply Eventually.of_forall
    intro h w
    have hi : Integrable (G h w) μ := (integrable_const (C w)).mono' (hGM h w)
      (hg.mono fun q hq => hGb h w q hq)
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hi.norm (integrable_const (C w)) (hg.mono fun q hq => hGb h w q hq)).trans_eq
        (by simp [C,mul_comm])))
  simpa [G,F,L] using hT

#print axioms ring_even_image_null_bound
#print axioms ring_measured_even_image_harmonic_limit
end SAQG.Full.Dynamics
