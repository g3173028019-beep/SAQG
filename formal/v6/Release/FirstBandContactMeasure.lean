import Release.FirstBandIsolation
import Release.FirstBandRelease
import Mathlib.Topology.Order.IntermediateValue

/-! Finish the measured first-window cut using the actual scalar lowest
loaded chart, the isolated diagonal pair and its triangular load law. -/
namespace SAQG.Release.FirstBandContactMeasure
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.MeasuredAllTimelike SAQG.Release.FirstBandIsolation
open SAQG.Release.FirstBandRelease
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def gapOutline (lam : ℝ → ℝ) (x t : ℝ) : ℝ := lam (x+t)-lam x

def inverseGap (lam : ℝ → ℝ) (x a b : ℝ) : ℝ → ℝ :=
  Function.invFunOn (gapOutline lam x) (Icc (0:ℝ) (min a b))

private theorem gap_strict (lam : ℝ → ℝ) (x d : ℝ) (hx : 0 ≤ x)
    (hS : StrictMonoOn lam (Ici (0:ℝ))) :
    StrictMonoOn (gapOutline lam x) (Icc 0 d) := by
  intro u hu v hv huv
  exact sub_lt_sub_right (hS (show x+u ∈ Ici (0:ℝ) from add_nonneg hx hu.1)
    (show x+v ∈ Ici (0:ℝ) from add_nonneg hx hv.1) (show x+u < x+v by linarith)) _

private theorem gap_cont (lam : ℝ → ℝ) (x d : ℝ) (hx : 0 ≤ x)
    (hC : ContinuousOn lam (Ici (0:ℝ))) :
    ContinuousOn (gapOutline lam x) (Icc 0 d) := by
  exact (hC.comp (by fun_prop) (fun u hu => show 0 ≤ x+u by linarith [hu.1])).sub continuousOn_const

private theorem contact_data (S : SpectralPort ι) (x a b s : ℝ) (hx : 0 ≤ x)
    (ha : 0 < a) (hb : 0 < b) (q : ℝ → ℝ)
    (hS : StrictMonoOn (lowest S) (Ici (0:ℝ)))
    (hD : ∀ c > 0, HasDerivAt (lowest S) (q c) c)
    (hq : ∀ c > 0, 0 ≤ q c)
    (hs₀ : 4*lowest S x < s) (hs₁ : s < 4*lowest S (x+min a b)) :
    ∃ D : Threshold.ContactWindowData (lowest S) q (inverseGap (lowest S) x a b) x (s-4*lowest S x),
      D.tmax ∈ Ioo (0:ℝ) (min a b) ∧
      4*lowest S (x+D.tmax) = s := by
  let d := min a b
  let lam := lowest S
  let f := gapOutline lam x
  let δ := s-4*lam x
  have hd : 0 < d := lt_min ha hb
  have hm := gap_strict lam x d hx hS
  have hc := gap_cont lam x d hx (lowest_lip_domain S).continuousOn
  have hI := hc.image_Ioo_of_strictMonoOn hd.le hm
  have hMem : δ/4 ∈ Ioo (f 0) (f d) := by
    unfold f gapOutline δ
    simp only [add_zero,sub_self]
    exact ⟨by linarith,by linarith⟩
  have htMem : δ/4 ∈ f '' Ioo 0 d := by rw [hI]; exact hMem
  obtain ⟨t,ht,he⟩ := htMem
  have hEq : 4*lam (x+t) = s := by
    change lam (x+t)-lam x = (s-4*lam x)/4 at he
    linarith
  have hSub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) d :=
    Icc_subset_Icc_right ht.2.le
  let D : Threshold.ContactWindowData lam q (inverseGap lam x a b) x δ :=
    { tmax := t
      deriv := fun u hu => hD (x+u) (by linarith [hu.1])
      nonneg := fun u hu => hq (x+u) (by linarith [hu.1])
      image := by
        change f '' Ioo 0 t = Ioo 0 (δ/4)
        rw [(hc.mono hSub).image_Ioo_of_strictMonoOn ht.1.le (hm.mono hSub)]
        change Ioo (f 0) (f t) = Ioo 0 (δ/4)
        rw [he]
        simp [f,gapOutline]
      inj := (hm.mono (Ioo_subset_Icc_self.trans hSub)).injOn
      inverse := fun u hu =>
        hm.injOn.leftInvOn_invFunOn ⟨hu.1.le,hu.2.le.trans ht.2.le⟩ }
  exact ⟨D,ht,hEq⟩

omit [Nonempty ι] in
private theorem density_lt_top (S : SpectralPort ι) (x a b δ : ℝ)
    (hx : 0 ≤ x) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    ∀ᵐ s ∂volume, actualClampedDensityENNReal S x a b s < ∞ := by
  let P := mixedExposureShearMeasure S x a b δ hx hd hg
  have hf : IsFiniteMeasure P.mu := P.finite
  have hRN : P.mu.rnDeriv volume =ᵐ[volume] actualClampedDensityENNReal S x a b := by
    unfold P
    rw [actual_mixed_measure_density S x a b δ hx hd hg]
    exact Measure.rnDeriv_withDensity _ (actualClampedDensity_measurable S x a b)
  filter_upwards [Measure.rnDeriv_lt_top P.mu volume,hRN] with s hs hn
  rwa [← hn]

private theorem scalar_load_measure (S : SpectralPort ι) (x a b s : ℝ) (hx : 0 ≤ x)
    (q : ℝ → ℝ) (hS : StrictMonoOn (lowest S) (Ici (0:ℝ)))
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (min a b)) (hstar : 4*lowest S (x+t)=s)
    (hs : 0 < s) :
    let f := fun u : ℝ => u*(q (x+u))^2/Real.sqrt (s-4*lowest S (x+u))
    let A := 2/(s*Real.sqrt s)
    (∫⁻ u in Ioc (0:ℝ) (min a b), ENNReal.ofReal u*equalBranchLoad (lowest S) q x s u) =
      ∫⁻ u in Ioo (0:ℝ) t, ENNReal.ofReal (A*f u) := by
  intro f A
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ioo (0:ℝ) t
  · have hu' : u ∈ Ioc (0:ℝ) (min a b) := ⟨hu.1,hu.2.le.trans ht.2.le⟩
    rw [indicator_of_mem hu,indicator_of_mem hu']
    have hlt : lowest S (x+u) < lowest S (x+t) :=
      hS (show x+u ∈ Ici (0:ℝ) from add_nonneg hx hu.1.le)
        (show x+t ∈ Ici (0:ℝ) from add_nonneg hx ht.1.le) (show x+u < x+t by linarith [hu.2])
    have h4 : 4*lowest S (x+u) < s := by linarith
    have hLam : 0 < lowest S (x+u) := by
      rw [lowest_eq S _ (by linarith [hu.1])]
      exact (loadedPort S _ (by linarith [hu.1])).positive _
    unfold equalBranchLoad
    rw [ite_eq_left ⟨hu.1,h4⟩]
    unfold oneBranchPairDensity pairDiscriminant
    have hSq : (Real.sqrt (lowest S (x+u)))^2 = lowest S (x+u) := Real.sq_sqrt hLam.le
    have hsum : (Real.sqrt (lowest S (x+u))+Real.sqrt (lowest S (x+u)))^2 =
      4*lowest S (x+u) := by nlinarith [hSq]
    rw [hsum,sub_self,show (0:ℝ)^2=0 by norm_num,sub_zero,mul_comm (s-4*lowest S (x+u)) s]
    rw [Real.sqrt_mul hs.le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),← ENNReal.ofReal_mul hu.1.le]
    congr 1
    unfold A f
    field_simp [hs.ne',(Real.sqrt_pos.mpr hs).ne',(Real.sqrt_pos.mpr (sub_pos.mpr h4)).ne']
  · rw [indicator_of_notMem hu]
    by_cases hu' : u ∈ Ioc (0:ℝ) (min a b)
    · rw [indicator_of_mem hu']
      have ht' : t ≤ u := le_of_not_gt (fun h => hu ⟨hu'.1,h⟩)
      have hl := (hS.monotoneOn (show x+t ∈ Ici (0:ℝ) from add_nonneg hx ht.1.le)
         (show x+u ∈ Ici (0:ℝ) from add_nonneg hx hu'.1.le) (show x+t ≤ x+u by linarith))
      unfold equalBranchLoad
      rw [ite_eq_right (fun h => by linarith [h.2]),mul_zero]
    · rw [indicator_of_notMem hu']

/-- The literal source contact formula is recovered a.e. from the actual
clamped spectral law when the physical derivative chart is supplied. -/
theorem actual_band_eleven (S : SpectralPort ι)
    (M x a b δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (q : ℝ → ℝ) (hq : Measurable q)
    (hqEq : ∀ c : ℝ, ∀ hc : 0 ≤ c, q c = (loadedPort S c hc).p (firstIndex S c hc))
    (hS : StrictMonoOn (lowest S) (Ici (0:ℝ))) (hD : ∀ c > 0, HasDerivAt (lowest S) (q c) c)
    (j₂ : ι) (h₂ : ∀ i, i ≠ firstIndex S x hx →
      (loadedPort S x hx).mass j₂ ≤ (loadedPort S x hx).mass i) :
    let P := mixedExposureShearMeasure S x a b δ hx hd hg
    let lo := 4*lowest S x
    let hi := min (4*lowest S (x+min a b))
      ((Real.sqrt (lowest S x)+Real.sqrt ((loadedPort S x hx).mass j₂))^2)
    MeasuredElevenCut P (lowest S) q (inverseGap (lowest S) x a b) M x lo hi := by
  intro P lo hi
  unfold MeasuredElevenCut
  have hF := ae_restrict_of_ae (s := Ioo lo hi) (density_lt_top S x a b δ hx hd hg)
  have hp := ae_restrict_of_ae (s := Ioo lo hi) (actual_mixed_density_representative S x a b δ hx hd hg)
  filter_upwards [hF,hp,ae_restrict_mem (μ := volume) (s := Ioo lo hi) measurableSet_Ioo] with s hsFin hsRep hs
  have hs' : 0 < s := by
    have h0 : 0 < lowest S x := by rw [lowest_eq S x hx]; exact (loadedPort S x hx).positive _
    unfold lo at hs
    linarith [hs.1]
  have hw (c : ℝ) (hc : 0 < c) : 0 ≤ q c := by
    rw [hqEq c hc.le]
    exact (loadedPort S c hc.le).p_nonneg _
  have hRight : s < 4*lowest S (x+min a b) := (lt_min_iff.mp hs.2).1
  obtain ⟨D,hDt,hCut⟩ := contact_data S x a b s hx ha hb q hS hD hw hs.1 hRight
  refine ⟨D,?_⟩
  let A := 2/(s*Real.sqrt s)
  let f := fun u : ℝ => u*(q (x+u))^2/Real.sqrt (s-4*lowest S (x+u))
  have ht : D.tmax ∈ Ioo (0:ℝ) (min a b) := hDt
  have hT := physical_first_band_triangle S x a b s hx ha hb q hq hqEq j₂ h₂ hs.2
  rw [scalar_load_measure S x a b s hx q hS D.tmax ht hCut hs'] at hT
  change actualClampedDensityENNReal S x a b s =
    ∫⁻ u in Ioo (0:ℝ) D.tmax, ENNReal.ofReal (A*f u) at hT
  have hA : 0 < A := by unfold A; positivity
  have hfm : Measurable f := by
    have hL := lowest_measurable S
    unfold f
    fun_prop
  have hP : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) D.tmax), 0 ≤ A*f u := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) D.tmax) measurableSet_Ioo] with u hu
    exact mul_nonneg hA.le (div_nonneg (mul_nonneg hu.1.le (sq_nonneg _)) (Real.sqrt_nonneg _))
  have hAfm : Measurable (fun u => A*f u) := measurable_const.mul hfm
  have hFin : (∫⁻ u in Ioo (0:ℝ) D.tmax, ENNReal.ofReal (A*f u)) ≠ ∞ := by
    rw [← hT]
    exact hsFin.ne
  have hI : IntegrableOn (fun u => A*f u) (Ioo (0:ℝ) D.tmax) :=
    (lintegral_ofReal_ne_top_iff_integrable hAfm.aestronglyMeasurable hP).1 hFin
  have hReal := congrArg ENNReal.toReal hT
  rw [← ofReal_integral_eq_lintegral_ofReal hI hP,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hP),integral_const_mul] at hReal
  change (actualClampedDensityENNReal S x a b s).toReal = spectralDensity P s at hsRep
  unfold clampedPairAbsorption Threshold.contactWindowCut
  rw [← hsRep,hReal]
  have hEq : (∫ u in Ioo (0:ℝ) D.tmax, f u) =
    ∫ u in Ioo (0:ℝ) D.tmax, u*q (x+u)^2/
      Real.sqrt ((s-lo)-4*(lowest S (x+u)-lowest S x)) := by
    apply integral_congr_ae
    exact ae_of_all _ fun u => by
      unfold f lo
      rw [show s-4*lowest S (x+u) = s-4*lowest S x-4*(lowest S (x+u)-lowest S x) by ring]
  rw [← hEq]
  unfold lo A
  rw [show 4*lowest S x+(s-4*lowest S x)=s by ring]
  have hCoeff : (2*Real.pi*(M/(32*Real.pi^2)))*s^2*(2/(s*Real.sqrt s)) =
      M*Real.sqrt s/(8*Real.pi) := by
    field_simp [Real.pi_ne_zero,hs'.ne',(Real.sqrt_pos.mpr hs').ne']
    rw [Real.sq_sqrt hs'.le]
    ring
  rw [← mul_assoc,hCoeff]

#print axioms actual_band_eleven

end
end SAQG.Release.FirstBandContactMeasure
