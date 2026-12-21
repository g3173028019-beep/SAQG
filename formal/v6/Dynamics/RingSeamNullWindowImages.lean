import Dynamics.RingSeamNullWindow

/-! Small-window quantitative control of the original nonzero images,
with Fubini and a common absolutely summable majorant. -/
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 1200000
local instance : SFinite ringTime := by unfold ringTime; infer_instance
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalPhysicalNullImage (S : SpectralPort ι) (x a b θ l : ℝ) (h w : ℤ) : ℝ :=
  ∫ q, ∫ t, ringPairImageTime (massSquaredMix q) θ l q.2 h w t ∂ringTime
    ∂ringPhysicalPairMeasure S x a b

theorem original_nonzero_image_time_window (S : SpectralPort ι)
    (x a b θ l δ s d η t : ℝ) (h w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hs : δ ≤ s) (hd : 0 ≤ d)
    (hη : 0 ≤ η) (ht : 0 ≤ t) (hg : ∀ i, δ ≤ S.mass i^2)
    (hθ : θ=0 ∨ θ=Real.pi) (hh : h ≠ 0) (hw : w ≠ 0)
    (hsmall : (axialGapMeasure S x a b).real {y | d < |y-s|} ≤ (a*b)*η) :
    ‖∫ q, ringPairImageTime (massSquaredMix q) θ l q.2 h w t
      ∂ringPhysicalPairMeasure S x a b‖ ≤
    ((a*b)*(d*(2/δ)+2*η)) * (Real.exp (-(δ/2)*t)*Real.exp (-ringRadius w l t)) := by
  let μ := ringPhysicalPairMeasure S x a b
  let φ := fun q : ResolvedPair => Real.cos (((w*h:ℤ):ℝ)*(2*Real.pi)*q.2)
  let f := fun q : ResolvedPair => Real.exp (-t*massSquaredMix q)*φ q
  let g := fun q : ResolvedPair => Real.exp (-t*s)*φ q
  let amp := Real.exp (-ringRadius w l t)*Real.cos ((w:ℝ)*θ)
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hp (q : ResolvedPair) : ‖φ q‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hφi : Integrable φ μ := (integrable_const 1).mono' hφ.aestronglyMeasurable
    (Eventually.of_forall hp)
  have hf : Integrable f μ := by
    apply (integrable_const (Real.exp (-t*δ))).mono' ?_ ?_
    · exact (((measurable_const.mul massSquaredMix_measurable).exp).mul hφ).aestronglyMeasurable
    · filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
      unfold f
      rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (hp q)).trans
        (Real.exp_le_exp.2 (by nlinarith [mul_nonneg ht (sub_nonneg.2 hq)]))
  have he : (∫ q, (Real.exp (-t*massSquaredMix q)-Real.exp (-t*s))*φ q ∂μ)
      = ∫ q, f q ∂μ := by
    simp only [sub_mul]
    change (∫ q, f q-g q ∂μ) = ∫ q, f q ∂μ
    rw [integral_sub hf (hφi.const_mul _)]
    unfold φ μ
    rw [integral_const_mul,physical_phase_cosine_integral_zero S x a b (w*h) (mul_ne_zero hw hh),
      mul_zero,sub_zero]
  have hz : Real.sin ((w:ℝ)*θ) = 0 := by
    rcases hθ with rfl | rfl
    · simp
    · exact Real.sin_int_mul_pi _
  have hA : (∫ q, ringPairImageTime (massSquaredMix q) θ l q.2 h w t ∂μ) =
      amp*(∫ q, f q ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun q => by
      unfold ringPairImageTime amp f φ
      dsimp only
      rw [Real.cos_add,hz,zero_mul,sub_zero,
        show 2*Real.pi*((w*h:ℤ):ℝ)*q.2=((w*h:ℤ):ℝ)*(2*Real.pi)*q.2 by ring,
        show -massSquaredMix q*t = -t*massSquaredMix q by ring]
      ring)
  have hB : ‖amp‖ ≤ Real.exp (-ringRadius w l t) := by
    unfold amp
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  rw [hA,← he,norm_mul]
  have H := original_mass_window_weighted_heat S x a b δ s d η t ha hb hδ hs hd hη ht hg hsmall φ hφ hp
  exact (mul_le_mul hB H (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

theorem original_null_image_fubini (S : SpectralPort ι)
    (x a b θ l δ : ℝ) (h w : ℤ) (hδ : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    let μ := ringPhysicalPairMeasure S x a b
    let F := fun t (q : ResolvedPair) => ringPairImageTime (massSquaredMix q) θ l q.2 h w t
    Integrable (fun t => ∫ q, F t q ∂μ) ringTime ∧
      originalPhysicalNullImage S x a b θ l h w = ∫ t, ∫ q, F t q ∂μ ∂ringTime := by
  intro μ F
  let E := fun t : ℝ => Real.exp (-δ*t)
  have hE : Integrable E ringTime :=
    integrableOn_exp_mul_Ioi (a:= -δ) (neg_lt_zero.mpr hδ) 0
  have hFm : Measurable (fun q : ℝ × ResolvedPair => F q.1 q.2) := by
    unfold F ringPairImageTime ringRadius massSquaredMix mix
    fun_prop
  have hi : Integrable (fun q : ℝ × ResolvedPair => F q.1 q.2) (ringTime.prod μ) := by
    have hb' : Integrable (fun q : ℝ × ResolvedPair => E q.1) (ringTime.prod μ) :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hE).comp_fst μ)
    apply hb'.mono' hFm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hFm.norm (by unfold E; fun_prop))).2
    filter_upwards [ringTime_ae] with t ht
    filter_upwards [ring_physical_pair_mass_gap S x a b δ hg] with q hq
    unfold F E ringPairImageTime
    rw [norm_mul,Real.norm_of_nonneg (by positivity),Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    have h0 : 0 ≤ ringRadius w l t := by unfold ringRadius; positivity
    have hR : Real.exp (-ringRadius w l t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 h0)
    refine (mul_le_of_le_one_right (Real.exp_pos _).le hR).trans ?_
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hq) ht.le)
  exact ⟨hi.integral_prod_left, (integral_integral_swap hi).symm⟩

theorem original_nonzero_image_window (S : SpectralPort ι)
    (x a b θ l δ s d η L : ℝ) (h w : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hs : δ ≤ s) (hd : 0 ≤ d)
    (hη : 0 ≤ η) (hL : 0 < L) (hl : L/2 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (hθ : θ=0 ∨ θ=Real.pi) (hh : h ≠ 0) (hw : w ≠ 0)
    (hsmall : (axialGapMeasure S x a b).real {y | d < |y-s|} ≤ (a*b)*η) :
    let P := pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl
    ‖originalPhysicalNullImage S x a b θ l h w‖ ≤
      ((a*b)*(d*(2/δ)+2*η)*(4/δ))*windingEnvelope P L w := by
  intro P
  let A := (a*b)*(d*(2/δ)+2*η)
  have hA : 0 ≤ A := by unfold A; positivity
  let B := windingEnvelope P L w
  have H := original_null_image_fubini S x a b θ l δ h w hδ hg
  rw [H.2]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, A*(ringHeatEnvelope P t*B) ∂ringTime := by
      refine integral_mono_ae H.1.norm (((ringHeatEnvelope_int P).mul_const B).const_mul A) ?_
      filter_upwards [ringTime_ae] with t ht
      have Ht := original_nonzero_image_time_window S x a b θ l δ s d η t h w
        ha hb hδ hs hd hη ht.le hg hθ hh hw hsmall
      have HP := ringImageBody_bound P w L l t ht hL hl
      have HP' : Real.exp (-(δ/2)*t)*Real.exp (-ringRadius w l t) ≤ ringHeatEnvelope P t*B := by
        simpa only [P,B,pointRingHeat,ringImageBody,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] using HP
      exact Ht.trans (mul_le_mul_of_nonneg_left HP' hA)
    _ = _ := by
      rw [integral_const_mul,integral_mul_const,ringHeatEnvelope_integral]
      unfold A B P pointRingHeat
      dsimp only
      rw [show 2*(1:ℝ)/(δ/2)=4/δ by field_simp <;> norm_num]
      ring

#print axioms original_nonzero_image_time_window
#print axioms original_null_image_fubini
#print axioms original_nonzero_image_window
end SAQG.Full.Dynamics
