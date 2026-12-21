import Release.FirstBandExposure

/-! Real pushforward of the complete two-exposure rectangle. No threshold
or symmetry of the two load windows is assumed. -/
namespace SAQG.Release.AllBandExposure
open MeasureTheory Set SAQG.Full.Dynamics
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

/-- Length of the genuine rectangular slice at total exposure \(\tau\). -/
def exposureProfile (a b t : ℝ) : ℝ :=
  max 0 (min a t-max 0 (t-b))

theorem exposureProfile_nonneg (a b t : ℝ) : 0 ≤ exposureProfile a b t :=
  le_max_left _ _

theorem exposureProfile_boundary (a b t : ℝ) (ht : t ≤ 0 ∨ a+b ≤ t) :
    exposureProfile a b t = 0 := by
  apply max_eq_left
  rcases ht with ht|ht
  · linarith [min_le_right a t,le_max_left 0 (t-b)]
  · linarith [min_le_left a t,le_max_right 0 (t-b)]

theorem exposureProfile_lipschitz (a b : ℝ) :
    LipschitzWith 2 (exposureProfile a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq,NNReal.coe_ofNat]
  let q (u : ℝ) := min a u-max 0 (u-b)
  unfold exposureProfile
  have h₁ : |min a s-min a t| ≤ |s-t| := by
    simpa using abs_min_sub_min_le_max a s a t
  have h₂ : |max (0:ℝ) (s-b)-max 0 (t-b)| ≤ |s-t| := by
    convert abs_max_sub_max_le_max (0:ℝ) (s-b) 0 (t-b) using 1
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    congr 1
    ring
  have h₃ : |q s-q t| ≤ 2*|s-t| := by
    have he : q s-q t = (min a s-min a t)-(max 0 (s-b)-max 0 (t-b)) := by
      unfold q
      ring
    rw [he]
    calc
      _ ≤ |min a s-min a t| + |max 0 (s-b)-max 0 (t-b)| := by
        rw [sub_eq_add_neg]
        simpa only [abs_neg] using abs_add_le (min a s-min a t) (-(max 0 (s-b)-max 0 (t-b)))
      _ ≤ _ := by linarith
  exact (show |max 0 (q s)-max 0 (q t)| ≤ |q s-q t| by
    simpa using abs_max_sub_max_le_max (0:ℝ) (q s) 0 (q t)).trans h₃

/-- The full rectangular mixture pushes forward to its piecewise-affine
slice profile: rise, plateau (if unequal widths), and fall. This literal
identity keeps the area normalization of the measured Q. -/
theorem exposure_sum_density (a b : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ q, g (q.1+q.2) ∂exposureMeasure a b) =
      ∫⁻ t, ENNReal.ofReal (exposureProfile a b t)*g t := by
  let V : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod volume
  let rect := (Ioc (0:ℝ) a) ×ˢ (Ioc (0:ℝ) b)
  let h : ℝ×ℝ → ℝ≥0∞ := rect.indicator (fun q => g (q.1+q.2))
  let k : ℝ×ℝ → ℝ≥0∞ :=
    ((fun p : ℝ×ℝ => (p.1,p.2-p.1)) ⁻¹' rect).indicator (fun p => g p.2)
  have hrect : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioc
  have hkm : Measurable k := (hg.comp measurable_snd).indicator
    (hrect.preimage (by fun_prop))
  have heq (q : ℝ×ℝ) : h q = k (q.1,q.1+q.2) := by
    have hQ : q.1+q.2-q.1 = q.2 := by ring
    simp [h,k,Set.indicator,Set.mem_preimage,hQ]
  have hS := (measurePreserving_prod_add (volume : Measure ℝ) volume).lintegral_comp hkm
  calc
    _ = ∫⁻ q, h q ∂V := by
      unfold exposureMeasure h V
      rw [Measure.prod_restrict,← lintegral_indicator hrect]
    _ = ∫⁻ q, k (q.1,q.1+q.2) ∂V := lintegral_congr heq
    _ = ∫⁻ p, k p ∂V := hS
    _ = ∫⁻ t : ℝ, ∫⁻ u : ℝ, k (u,t) := lintegral_prod_symm k hkm.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      let L := max 0 (t-b)
      let R := min a t
      have hSlice : (fun u : ℝ => k (u,t)) =ᵐ[volume]
          (Ioo L R).indicator (fun _ => g t) := by
        have hne (q : ℝ) : ∀ᵐ u : ℝ ∂volume, u ≠ q := by
          rw [ae_iff]
          simp
        filter_upwards [hne (t-b),hne a] with u hu₁ hu₂
        have hI : (u,t-u) ∈ rect ↔ u ∈ Ioo L R := by
          simp only [rect,mem_prod,mem_Ioc,mem_Ioo,L,R,max_lt_iff,lt_min_iff]
          constructor
          · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            exact ⟨⟨h₁,by linarith [lt_of_le_of_ne (show t-b≤u by linarith) hu₁.symm]⟩,
              ⟨lt_of_le_of_ne h₂ hu₂,by linarith⟩⟩
          · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
            exact ⟨⟨h₁,h₃.le⟩,by linarith,by linarith⟩
        simp [k,Set.indicator,Set.mem_preimage,hI]
      rw [lintegral_congr_ae hSlice,lintegral_indicator measurableSet_Ioo,lintegral_const,
        Measure.restrict_apply_univ,Real.volume_Ioo,mul_comm]
      by_cases hLR : L ≤ R
      · have h' : 0 ≤ R-L := sub_nonneg.mpr hLR
        show ENNReal.ofReal (R-L)*g t = ENNReal.ofReal (max 0 (R-L))*g t
        rw [max_eq_right h']
      · have h' : R-L ≤ 0 := sub_nonpos.mpr (le_of_not_ge hLR)
        show ENNReal.ofReal (R-L)*g t = ENNReal.ofReal (max 0 (R-L))*g t
        rw [max_eq_left h',ENNReal.ofReal_of_nonpos h',ENNReal.ofReal_zero]

#print axioms exposureProfile_lipschitz
#print axioms exposure_sum_density

end
end SAQG.Release.AllBandExposure
