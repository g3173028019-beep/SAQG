import Dynamics.RingWeakQuartet
import Dynamics.RingKineticDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A classical mixed derivative of the signed rectangle extension of
the physical weak-load seam work. The extension is matched to the
*actual* original positive-load work by an absolutely convergent
winding/exposure/proper-time exchange. Negative loads are not needed
as a physical operation. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics

local instance : SFinite ringTime := by unfold ringTime; infer_instance

def weakPointImage (δ y l : ℝ) (w : ℤ) : ℝ :=
  kineticMassImage (max δ y) (kineticWindingDistance w l)

private theorem weakPointImage_ring (δ y l : ℝ) (w : ℤ) (hd : 0 < δ) :
    weakPointImage δ y l w =
      ringImage (pointRingHeat (max δ y) δ hd (le_max_left _ _)) w l := by
  unfold weakPointImage kineticMassImage ringImage ringImageBody pointRingHeat
  apply integral_congr_ae
  filter_upwards with t
  have hD : kineticWindingDistance w l ^2 = ((w:ℝ)*l)^2 := by
    unfold kineticWindingDistance
    simp only [mul_pow,sq_abs]
  rw [hD,← Real.exp_add,sub_eq_add_neg]
  rfl

private theorem weakPointImage_bound (δ y l : ℝ) (w : ℤ) (hd : 0 < δ) (hl : 0 < l) :
    ‖weakPointImage δ y l w‖ ≤ ringImage (pointRingHeat δ δ hd le_rfl) w l := by
  rw [weakPointImage_ring δ y l w hd,Real.norm_of_nonneg (ringImage_pos _ w l hl).le]
  apply integral_mono_ae (ringImageBody_integrable _ w l hl) (ringImageBody_integrable _ w l hl)
  filter_upwards [ringTime_ae] with t ht
  unfold ringImageBody pointRingHeat
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg (sub_nonneg.2 (le_max_left δ y)) ht.le])

private theorem weakPointImage_continuous (δ l : ℝ) (w : ℤ) (hd : 0 < δ) :
    Continuous (fun y => weakPointImage δ y l w) := by
  apply continuous_iff_continuousAt.2
  intro y
  exact ((kineticMassImage_hasDerivAt (max δ y) (kineticWindingDistance w l)
    (hd.trans_le (le_max_left _ _))).continuousAt.comp
      (continuous_const.max continuous_id).continuousAt)

def weakQuartetPoint (δ y l : ℝ) : ℝ :=
  (8*Real.pi)⁻¹ * ∑' w : ℤ, seamWindingWeight w*weakPointImage δ y l w

private theorem weakQuartetPoint_bound_one (δ y l : ℝ) (w : ℤ) (hd : 0 < δ) (hl : 0 < l) :
    ‖seamWindingWeight w*weakPointImage δ y l w‖ ≤ ringImage (pointRingHeat δ δ hd le_rfl) w l := by
  have h := abs_le.1 (Real.abs_cos_le_one ((w:ℝ)*Real.pi))
  have hC : ‖seamWindingWeight w‖ ≤ 1 := by
    unfold seamWindingWeight
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hC).trans (weakPointImage_bound δ y l w hd hl)

theorem weakQuartetPoint_continuous (δ l : ℝ) (hd : 0 < δ) (hl : 0 < l) :
    Continuous (fun y => weakQuartetPoint δ y l) := by
  let P := pointRingHeat δ δ hd le_rfl
  have hs : Summable (fun w : ℤ => ringImage P w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  unfold weakQuartetPoint
  apply Continuous.const_mul
  exact continuous_tsum (fun w => (weakPointImage_continuous δ l w hd).const_mul _)
    hs (fun w y => weakQuartetPoint_bound_one δ y l w hd hl)

/-- Every genuine finite winding exhaustion converges to the same
mixed coefficient; no cutoff value is assigned to a divergent sum. -/
theorem weakQuartetPoint_hasSum (δ y l : ℝ) (hd : 0 < δ) (hl : 0 < l) :
    HasSum (fun w : ℤ => (8*Real.pi)⁻¹*(seamWindingWeight w*weakPointImage δ y l w))
      (weakQuartetPoint δ y l) := by
  let P := pointRingHeat δ δ hd le_rfl
  have hs : Summable (fun w : ℤ => ringImage P w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable P 0 l hl
  have H := hs.of_norm_bounded (fun w => weakQuartetPoint_bound_one δ y l w hd hl)
  exact H.hasSum.mul_left _

theorem weakQuartetPoint_exact (δ y l : ℝ) (hd : 0 < δ) (hy : δ ≤ y) (hl : 0 < l) :
    weakQuartetPoint δ y l = seamMeanDensity (kineticPairHeat (Real.sqrt y)
      (Real.sqrt_pos.2 (hd.trans_le hy))) l := by
  have hy0 := hd.trans_le hy
  unfold weakQuartetPoint
  rw [seamMeanDensity_images _ _ hl]
  congr 1
  apply tsum_congr
  intro w
  rw [weakPointImage_ring δ y l w hd]
  unfold ringImage ringImageBody pointRingHeat kineticPairHeat
  simp only [max_eq_right hy,Real.sq_sqrt hy0.le]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]

private theorem weakPointImage_exposure (S : SpectralPort ι) (x a b δ l : ℝ) (w : ℤ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hy : δ ≤ S.mass (default:ι)^2+x) (hl : 0 < l) :
    ringImage (singleAxialLoadedHeat S x a b ha hb) w l =
      ∫ q, weakPointImage δ (S.mass (default:ι)^2+x+q.1+q.2) l w ∂exposureMeasure a b := by
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let y := S.mass (default:ι)^2+x
  change δ ≤ y at hy
  let P := pointRingHeat δ δ hd le_rfl
  let F := fun qt : (ℝ×ℝ)×ℝ =>
    Real.exp (-max δ (y+qt.1.1+qt.1.2)*qt.2)*Real.exp (-ringRadius w l qt.2)
  have hF : Measurable F := by unfold F ringRadius; fun_prop
  have htprod : ∀ᵐ qt ∂μ.prod ringTime, 0 < qt.2 := by
    refine (Measure.ae_prod_iff_ae_ae
      ((measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))).preimage measurable_snd)).2 ?_
    exact ae_of_all μ (fun _ => ringTime_ae)
  have hI : Integrable F (μ.prod ringTime) := by
    refine ((ringImageBody_integrable P w l hl).comp_snd μ).mono' hF.aestronglyMeasurable ?_
    filter_upwards [htprod] with qt ht
    unfold F P ringImageBody pointRingHeat
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h : 0 ≤ (max δ (y+qt.1.1+qt.1.2)-δ)*qt.2 :=
      mul_nonneg (sub_nonneg.2 (le_max_left _ _)) ht.le
    exact Real.exp_le_exp.2 (by nlinarith [h])
  have hA (t : ℝ) (ht : 0 < t) :
      axialHeat S x a b t = ∫ q, Real.exp (-t*(y+q.1+q.2)) ∂μ := by
    have hQ : Integrable (fun q : ℝ×ℝ => Real.exp (-t*(y+q.1+q.2))) μ := by
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
      filter_upwards [exposure_support_inner a b] with q hq
      have hY : 0 ≤ y+q.1+q.2 := by linarith [hd,hq.1.1,hq.2.1]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hY)
    rw [singleAxialHeat_exposure S x a b t hx ha.le hb.le ht.le]
    unfold μ exposureMeasure at hQ ⊢
    rw [integral_prod _ hQ]
    simp_rw [intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_of_le hb.le]
    apply integral_congr_ae
    filter_upwards with u
    apply integral_congr_ae
    filter_upwards with v
    unfold y
    congr 1
    ring
  calc
    _ = ∫ t, ∫ q, F (q,t) ∂μ ∂ringTime := by
      apply integral_congr_ae
      filter_upwards [ringTime_ae] with t ht
      unfold ringImageBody singleAxialLoadedHeat loadedAxialHeat F
      dsimp only
      rw [hA t ht,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [exposure_support_inner a b] with q hq
      have hY : δ ≤ y+q.1+q.2 := by linarith [hq.1.1,hq.2.1]
      rw [max_eq_right hY]
      congr 1
      apply congrArg Real.exp
      ring
    _ = ∫ q, ∫ t, F (q,t) ∂ringTime ∂μ := (integral_integral_swap hI).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      rw [weakPointImage_ring δ _ l w hd]
      rfl

def weakQuartetSignedExtension (δ y l a b : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..a, ∫ v in (0:ℝ)..b, weakQuartetPoint δ (y+u+v) l

theorem weakQuartetSignedExtension_eq (S : SpectralPort ι) (x a b δ l : ℝ)
    (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hy : δ ≤ S.mass (default:ι)^2+x) (hl : 0 < l) :
    weakQuartetSignedExtension δ (S.mass (default:ι)^2+x) l a b =
      seamMeanDensity (singleAxialLoadedHeat S x a b ha hb) l := by
  let y := S.mass (default:ι)^2+x
  let μ := exposureMeasure a b
  letI : IsFiniteMeasure μ := by unfold μ exposureMeasure; infer_instance
  let R := pointRingHeat δ δ hd le_rfl
  let f := fun w (q : ℝ×ℝ) => seamWindingWeight w*weakPointImage δ (y+q.1+q.2) l w
  have hB : Measurable (fun q : ℝ×ℝ => weakQuartetPoint δ (y+q.1+q.2) l) :=
    ((weakQuartetPoint_continuous δ l hd hl).comp (by fun_prop)).measurable
  have hF (w : ℤ) : Integrable (f w) μ := by
    apply (integrable_const (ringImage R w l)).mono'
    · exact (((weakPointImage_continuous δ l w hd).comp
        (show Continuous (fun q : ℝ×ℝ => y+q.1+q.2) by fun_prop)).const_mul _).aestronglyMeasurable
    · exact ae_of_all _ (fun q => weakQuartetPoint_bound_one δ (y+q.1+q.2) l w hd hl)
  have hsR : Summable (fun w : ℤ => ringImage R w l) :=
    by simpa only [mul_zero,Real.cos_zero,one_mul] using windingEnergy_summable R 0 l hl
  have hs : Summable (fun w : ℤ => ∫ q, ‖f w q‖ ∂μ) := by
    refine (hsR.mul_left (μ.real univ)).of_norm_bounded (fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),← smul_eq_mul,← integral_const]
    exact integral_mono (hF w).norm (integrable_const _)
      (fun q => weakQuartetPoint_bound_one δ (y+q.1+q.2) l w hd hl)
  have hI : Integrable (fun q : ℝ×ℝ => weakQuartetPoint δ (y+q.1+q.2) l) μ := by
    refine (integrable_const ((8*Real.pi)⁻¹*(∑' w : ℤ, ringImage R w l))).mono'
      hB.aestronglyMeasurable (ae_of_all _ (fun q => ?_))
    unfold weakQuartetPoint
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (8*Real.pi)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      (tsum_of_norm_bounded hsR.hasSum (fun w => weakQuartetPoint_bound_one δ (y+q.1+q.2) l w hd hl))
      (by positivity)
  have hμ : (∫ q, weakQuartetPoint δ (y+q.1+q.2) l ∂μ) =
      weakQuartetSignedExtension δ y l a b := by
    unfold μ exposureMeasure at hI ⊢
    rw [integral_prod _ hI]
    simp_rw [weakQuartetSignedExtension,intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_of_le hb.le]
  rw [← hμ,seamMeanDensity_images _ _ hl]
  change (∫ q, (8*Real.pi)⁻¹ * (∑' w : ℤ, f w q) ∂μ) = _
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hF hs]
  congr 1
  apply tsum_congr
  intro w
  unfold f
  rw [integral_const_mul,weakPointImage_exposure S x a b δ l w hx ha hb hd hy hl]

theorem weakQuartetSignedExtension_mixed_derivative (δ y l : ℝ)
    (hd : 0 < δ) (hl : 0 < l) :
    HasDerivAt (fun b => deriv (fun a => weakQuartetSignedExtension δ y l a b) 0)
      (weakQuartetPoint δ y l) 0 := by
  let g := fun u v => weakQuartetPoint δ (y+u+v) l
  have hG : Continuous (Function.uncurry g) := (weakQuartetPoint_continuous δ l hd hl).comp
    (by fun_prop)
  have hFirst (b : ℝ) : deriv (fun a => weakQuartetSignedExtension δ y l a b) 0 =
      ∫ v in (0:ℝ)..b, g 0 v := by
    let f := fun u => ∫ v in (0:ℝ)..b, g u v
    have hf : Continuous f :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hG 0 b
    exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 0)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).deriv
  simp_rw [hFirst]
  have hg : Continuous (g 0) := by
    change Continuous (fun v : ℝ => weakQuartetPoint δ (y+0+v) l)
    exact (weakQuartetPoint_continuous δ l hd hl).comp (by fun_prop)
  have H := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  simpa only [g,add_zero] using H

/-- The original fixed-mass relation, with the actual base mass
`m²=m₀²+x`, and no moving-intercept or varying-F differentiation. -/
theorem singleWeakQuartet_classical_kinetic (S : SpectralPort ι) (x l : ℝ)
    (hx : 0 ≤ x) (hl : 0 < l) :
    let δ := S.mass (default:ι)^2
    let m := singleLoadedBaseMass S x
    let hm := singleLoadedBaseMass_pos S x hx
    HasDerivAt (fun b => deriv (fun a => weakQuartetSignedExtension δ (δ+x) l a b) 0)
      (((kineticPairRing m hm 0 l+3*kineticPairRing m hm Real.pi l)/4)/m^2) 0 := by
  intro δ m hm
  have hd : 0 < δ := pow_pos (S.positive _) _
  have hy : δ ≤ δ+x := le_add_of_nonneg_right hx
  have H := weakQuartetSignedExtension_mixed_derivative δ (δ+x) l hd hl
  rw [weakQuartetPoint_exact δ (δ+x) l hd hy hl] at H
  have h : (kineticPairRing m hm 0 l+3*kineticPairRing m hm Real.pi l)/4 =
      m^2*seamMeanDensity (kineticPairHeat m hm) l :=
    (singleWeakQuartet_kinetic_readout S x l hx).symm
  rw [h,mul_div_cancel_left₀ _ (pow_pos hm 2).ne']
  exact H

#print axioms weakQuartetPoint_hasSum
#print axioms singleWeakQuartet_classical_kinetic
#print axioms weakQuartetSignedExtension_eq
#print axioms weakQuartetSignedExtension_mixed_derivative
end SAQG.Full.Dynamics
