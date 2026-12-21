import Release.AllBandKallenAbel
import Release.PhysicalAbelCharts
import Release.AbelAmplitude

/-! The actual weighted clamped density is regular at every positive probe,
including pair thresholds and rectangular exposure corners. -/
namespace SAQG.Release.AllBandRegularity
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LoadedBranches SAQG.Full.Dynamics.LoadedBranchChart
open SAQG.Release.AllBandExposure SAQG.Release.MeasuredPairThresholds
open SAQG.Release.AbelTransport SAQG.Release.AllBandKallenAbel
open SAQG.Release.PhysicalAbelCharts SAQG.Release.AbelClosedSourceChart
open SAQG.Release.AbelTranslation SAQG.Release.AbelAmplitude
open SAQG.Release.MeasuredAllTimelike
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (S : SpectralPort ι) (hv : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
variable (ij : ι×ι) (x a b : ℝ)

private theorem nonneg_opening (hx : 0 ≤ x) (hT : 0 ≤ a+b) (y : ℝ) :
    0 ≤ pairOpening S hv hd ij x a b y := by
  let A := loadThreshold S hv hd ij x
  by_cases hy : y ∈ Ioo (A 0) (A (a+b))
  · have hIm := (loadThreshold_cont S hv hd ij x (a+b) hx).image_Ioo_of_strictMonoOn
      hT (loadThreshold_strict S hv hd ij x (a+b) hx)
    have hy' : y ∈ A '' Ioo 0 (a+b) := by rwa [hIm]
    obtain ⟨t,ht,rfl⟩ := hy'
    have hInv : Function.invFunOn A (Icc 0 (a+b)) (A t) = t :=
      (loadThreshold_strict S hv hd ij x _ hx).injOn.leftInvOn_invFunOn
        (Ioo_subset_Icc_self ht)
    unfold pairOpening openingDensity
    rw [ite_eq_left hy,hInv]
    have h := add_nonneg hx ht.1.le
    exact div_nonneg
      (by unfold loadNumerator; positivity [exposureProfile_nonneg a b t,
        projector_pos S hv hd ij.1 (x+t) h,projector_pos S hv hd ij.2 (x+t) h])
      (pair_edge_slope_pos S hv hd ij h).le
  · rw [pairOpening,openingDensity,ite_eq_right hy]

private theorem actual_pair_fixed_measure (s R d : ℝ)
    (hR : s-R < loadThreshold S hv hd ij x 0)
    (hf : ∀ y ∈ Icc (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)),
      d ≤ y-transverseEdge S hv hd ij x a b y) (hP : ∀ y, 0 ≤ pairOpening S hv hd ij x a b y) :
    (∫⁻ y in Ioo (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)),
      ENNReal.ofReal (pairOpening S hv hd ij x a b y) *
        transversalKernel S hv hd ij x a b s y) =
    ∫⁻ h in Ioc (0:ℝ) R, ENNReal.ofReal ((Real.sqrt h)⁻¹ *
      (pairOpening S hv hd ij x a b (s-h) *
        transverseFactor d (s-transverseEdge S hv hd ij x a b (s-h)))) := by
  let A := loadThreshold S hv hd ij x
  let P := pairOpening S hv hd ij x a b
  let B := transverseEdge S hv hd ij x a b
  let J := Ioo (A 0) (A (a+b))
  let Q (y : ℝ) := (Real.sqrt (s-y))⁻¹*(P y*transverseFactor d (s-B y))
  calc
    _ = ∫⁻ y in Ioo (s-R) s, ENNReal.ofReal (Q y) := by
      rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ J
      · rw [indicator_of_mem hy]
        by_cases hys : y < s
        · rw [indicator_of_mem (show y ∈ Ioo (s-R) s from ⟨hR.trans hy.1,hys⟩)]
          have hI := Ioo_subset_Icc_self hy
          have hE : closedLoadInv S hv hd ij x a b y = loadInv S hv hd ij x a b y := by
            unfold closedLoadInv sourceClamp
            rw [max_eq_right hI.1,min_eq_right hI.2]
          have hF : d ≤ s-B y := (hf y hI).trans (by linarith)
          change ENNReal.ofReal (P y) * _ = ENNReal.ofReal (Q y)
          rw [transversalKernel,ite_eq_left hys,← ENNReal.ofReal_mul (hP y)]
          congr 1
          have he : transverseFactor d (s-B y) =
              (Real.sqrt (s-minusEdge S hv hd ij (x+loadInv S hv hd ij x a b y)))⁻¹ := by
            unfold transverseFactor
            rw [max_eq_right hF]
            unfold B transverseEdge
            rw [hE]
          rw [show Q y = (Real.sqrt (s-y))⁻¹*(P y*transverseFactor d (s-B y)) from rfl,he]
          unfold loadInv
          ring
        · rw [indicator_of_notMem (show y ∉ Ioo (s-R) s from fun h => hys h.2)]
          simp [transversalKernel,hys]
      · rw [indicator_of_notMem hy]
        have hp : P y = 0 := ite_eq_right hy
        simp [Q,hp,Set.indicator]
    _ = ∫⁻ h in Ioo (0:ℝ) R, ENNReal.ofReal (Q (s-h)) :=
      reflected_opening_change s R (fun y => ENNReal.ofReal (Q y))
    _ = _ := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      apply lintegral_congr
      intro h
      simp [Q,P,B,show s-(s-h)=h by ring]

private theorem pair_Bochner_integrable (hx : 0 ≤ x) (hT : 0 < a+b) (s R d : ℝ)
    (hd' : 0 < d) :
    IntegrableOn (fun h : ℝ => (Real.sqrt h)⁻¹ *
      (pairOpening S hv hd ij x a b (s-h) *
        transverseFactor d (s-transverseEdge S hv hd ij x a b (s-h)))) (Ioc 0 R) := by
  obtain ⟨K,H,hP,hH⟩ := opening_lipschitz_bounded S hv hd ij x a b hx hT
  obtain ⟨L,hB⟩ := transverse_edge_lipschitz S hv hd ij x a b hx hT
  obtain ⟨T,hD⟩ := transverseFactor_lipschitz d hd'
  let C := H*(Real.sqrt d)⁻¹
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  apply ((sqrtInv_integrable R).mul_const C).mono'
  · exact (Measurable.mul (measurable_id.sqrt.inv)
      ((hP.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
       (hD.continuous.measurable.comp (measurable_const.sub
        (hB.continuous.measurable.comp (measurable_const.sub measurable_id)))))).aestronglyMeasurable
  · exact Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hH (s-h)) (transverseFactor_bound d _ hd') (abs_nonneg _) hH0)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- The ENNReal pair integral equals a finite actual Bochner integral,
uniformly represented over each fixed compact probe range. -/
theorem compact_actual_pair (hx : 0 ≤ x) (hT : 0 < a+b) (l r : ℝ) :
    ∃ p : ℝ → ℝ, ∃ K : ℝ≥0, LipschitzOnWith K p (Icc l r) ∧
      ∀ s ∈ Icc l r,
        (∫⁻ y in Ioo (loadThreshold S hv hd ij x 0) (loadThreshold S hv hd ij x (a+b)),
         ENNReal.ofReal (pairOpening S hv hd ij x a b y) *
           transversalKernel S hv hd ij x a b s y) = ENNReal.ofReal (p s) ∧ 0 ≤ p s := by
  let A := loadThreshold S hv hd ij x
  let P := pairOpening S hv hd ij x a b
  let B := transverseEdge S hv hd ij x a b
  let R := max 1 (r-A 0+1)
  obtain ⟨d,hd',hf⟩ := separation_floor S hv hd ij x a b hx hT.le
  obtain ⟨KP,PB,hP,hPB⟩ := opening_lipschitz_bounded S hv hd ij x a b hx hT
  obtain ⟨KB,hB⟩ := transverse_edge_lipschitz S hv hd ij x a b hx hT
  obtain ⟨K,hK⟩ := fixed_abel_kallen_lipschitz P B d l r R hd' KP KB PB hP hPB hB
  refine ⟨translatedAbel (fun s y => P y*transverseFactor d (s-B y)) R,K,hK,?_⟩
  intro s hs
  have hR : s-R < A 0 := by linarith [le_max_right 1 (r-A 0+1),hs.2]
  have hI := pair_Bochner_integrable S hv hd ij x a b hx hT s R d hd'
  have hn : ∀ h : ℝ, 0 ≤ (Real.sqrt h)⁻¹*(P (s-h)*transverseFactor d (s-B (s-h))) := by
    intro h
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (nonneg_opening S hv hd ij x a b hx hT.le _)
        (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  constructor
  · rw [actual_pair_fixed_measure S hv hd ij x a b s R d hR hf
      (nonneg_opening S hv hd ij x a b hx hT.le)]
    exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)).symm
  · exact integral_nonneg hn

include hv hd in
/-- This is a statement for the actual measured representative, not for
an arbitrarily reassigned Radon–Nikodym function at null-energy points. -/
theorem actual_weighted_lipschitz (x a b l r : ℝ) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    (∀ s ∈ Icc l r, actualClampedDensityENNReal S x a b s < ∞) ∧
    ∃ C : ℝ≥0, LipschitzOnWith C
      (fun s => s*(actualClampedDensityENNReal S x a b s).toReal) (Icc l r) := by
  classical
  choose p K hK he using
    fun ij : ι×ι => compact_actual_pair S hv hd ij x a b hx (add_pos ha hb) l r
  have hE (s : ℝ) (hs : s ∈ Icc l r) :
      ENNReal.ofReal s*actualClampedDensityENNReal S x a b s =
        ENNReal.ofReal (∑ ij : ι×ι, p ij s) := by
    rw [actual_weighted_abel_ennreal S hv hd x a b s hx ha hb (hl.trans_le hs.1)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun ij _ => (he ij s hs).2)]
    exact Finset.sum_congr rfl fun ij _ => (he ij s hs).1
  have hfinite (s : ℝ) (hs : s ∈ Icc l r) : actualClampedDensityENNReal S x a b s < ∞ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro ht
    have e := hE s hs
    rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hl.trans_le hs.1)).ne'] at e
    exact ENNReal.ofReal_ne_top e.symm
  have hR (s : ℝ) (hs : s ∈ Icc l r) :
      s*(actualClampedDensityENNReal S x a b s).toReal = ∑ ij : ι×ι, p ij s := by
    have H := congrArg ENNReal.toReal (hE s hs)
    have hPsum : 0 ≤ ∑ ij : ι×ι, p ij s := Finset.sum_nonneg fun ij _ => (he ij s hs).2
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hl.trans_le hs.1).le,
      ENNReal.toReal_ofReal hPsum] using H
  refine ⟨hfinite,∑ ij, K ij,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  simp only [hR s hs,hR t ht,Real.dist_eq,NNReal.coe_sum]
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun ij _ => by simpa only [Real.dist_eq] using (hK ij).dist_le_mul s hs t ht)

#print axioms compact_actual_pair
#print axioms actual_weighted_lipschitz

end
end SAQG.Release.AllBandRegularity
