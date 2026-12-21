import Release.Threshold
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Quantitative regularity of the actual first-`11` reduced cut
formula after its verified load-to-eigengap substitution.
The smooth profile belongs to the *clamped* spectrum. -/
namespace SAQG.Release.FirstBandProfile
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 550000

def average (R : ℝ → ℝ) (d : ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) 1, Threshold.betaWeight u*R (d*u/4)

def weight (R : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  (Real.sqrt s*(s-s₀)*Real.sqrt (s-s₀)/(8*s))*average R (s-s₀)

def density (R : ℝ → ℝ) (s₀ s : ℝ) : ℝ := weight R s₀ s/s

private theorem beta_nonneg (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 ≤ Threshold.betaWeight u :=
  div_nonneg hu.1.le (Real.sqrt_nonneg _)

theorem average_measurable (R : ℝ → ℝ) (hR : Measurable R) : Measurable (average R) := by
  unfold average
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((show Measurable fun p : ℝ×ℝ => Threshold.betaWeight p.2 by
    unfold Threshold.betaWeight; fun_prop).mul (hR.comp (show Measurable
      (fun p : ℝ×ℝ => p.1*p.2/4) by fun_prop))).stronglyMeasurable

theorem density_measurable (R : ℝ → ℝ) (hR : Measurable R) (s₀ : ℝ) :
    Measurable (density R s₀) := by
  unfold density weight
  have hAvg := (average_measurable R hR).comp (measurable_id.sub_const s₀)
  fun_prop

theorem density_normalization (R : ℝ → ℝ) (s₀ M s : ℝ) (hs₀ : 0 < s₀) (hs : s₀ < s) :
    (2*Real.pi*(M/(32*Real.pi^2)))*s^2*density R s₀ s =
      Threshold.firstWindowCut R s₀ M (s-s₀) := by
  rw [Threshold.loaded_cut_exact R s₀ M _ (sub_pos.mpr hs)]
  unfold density weight average
  rw [show s₀+(s-s₀) = s by ring]
  field_simp [Real.pi_ne_zero,(hs₀.trans hs).ne']
  ring

private theorem average_integrable (R : ℝ → ℝ) (hR : Measurable R) (D d : ℝ)
    (C : ℝ≥0) (hC : LipschitzOnWith C R (Icc (0:ℝ) (D/4))) (hd : d ∈ Icc (0:ℝ) D) :
    IntegrableOn (fun u : ℝ => Threshold.betaWeight u*R (d*u/4)) (Ioo (0:ℝ) 1) := by
  have hD : 0 ≤ D := hd.1.trans hd.2
  have hB (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : ‖R (d*u/4)‖ ≤ ‖R 0‖+(C:ℝ)*(D/4) := by
    have hu' : d*u/4 ∈ Icc (0:ℝ) (D/4) := ⟨div_nonneg (mul_nonneg hd.1 hu.1.le) (by norm_num),by
      have HH := mul_le_mul_of_nonneg_left hu.2.le hd.1
      linarith [hd.2]⟩
    have h := hC.dist_le_mul (d*u/4) hu' 0 (show (0:ℝ) ∈ Icc 0 (D/4) from ⟨le_rfl,by positivity⟩)
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hu'.1] at h
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ |R (d*u/4)-R 0|+|R 0| := by
        nth_rw 1 [← sub_add_cancel (R (d*u/4)) (R 0)]
        exact abs_add_le (R (d*u/4)-R 0) (R 0)
      _ ≤ _ := by
        rw [add_comm (|R 0|)]
        exact add_le_add (h.trans (mul_le_mul_of_nonneg_left hu'.2 C.2)) le_rfl
  apply (Threshold.beta_weight_integrable.norm.mul_const (‖R 0‖+(C:ℝ)*(D/4))).mono'
  · exact ((show Measurable Threshold.betaWeight by unfold Threshold.betaWeight; fun_prop).mul
      (hR.comp (show Measurable (fun u : ℝ => d*u/4) by fun_prop))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB u hu) (norm_nonneg _)

/-- The rescaled genuine Abel quadrature is Lipschitz all the way to
its lower endpoint when the removable load ratio has a Lipschitz
representative there. The constant is precisely C/3. -/
theorem average_lipschitz (R : ℝ → ℝ) (hR : Measurable R) (D : ℝ)
    (C : ℝ≥0) (hC : LipschitzOnWith C R (Icc (0:ℝ) (D/4))) :
    LipschitzOnWith (C/3) (average R) (Icc 0 D) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro d hd e he
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_div,NNReal.coe_ofNat]
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  have h₁ := average_integrable R hR D d C hC hd
  have h₂ := average_integrable R hR D e C hC he
  let k := (C:ℝ)*|d-e|/4
  have hk : 0 ≤ k := by unfold k; positivity
  have h := norm_integral_le_of_norm_le
    (g := fun u => k*Threshold.betaWeight u)
    (Threshold.beta_weight_integrable.const_mul k) (μ:=μ) (f := fun u =>
      Threshold.betaWeight u*R (d*u/4)-Threshold.betaWeight u*R (e*u/4)) (by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with u hu
        have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) D) : t*u/4 ∈ Icc (0:ℝ) (D/4) :=
          ⟨div_nonneg (mul_nonneg ht.1 hu.1.le) (by norm_num),by linarith [mul_le_mul_of_nonneg_left hu.2.le ht.1,ht.2]⟩
        have hR' := hC.dist_le_mul (d*u/4) (hx d hd) (e*u/4) (hx e he)
        rw [Real.dist_eq,Real.dist_eq,show d*u/4-e*u/4 = (d-e)*(u/4) by ring,
          abs_mul,abs_of_nonneg (div_nonneg hu.1.le (by norm_num : 0 ≤ (4:ℝ)))] at hR'
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (beta_nonneg u hu)]
        have hB : |R (d*u/4)-R (e*u/4)| ≤ k := by
          unfold k
          nlinarith [mul_le_mul_of_nonneg_left hu.2.le
            (show 0 ≤ (C:ℝ)*|d-e|/4 by positivity)]
        exact (mul_le_mul_of_nonneg_left hB (beta_nonneg u hu)).trans_eq (mul_comm _ _))
  rw [integral_sub h₁ h₂,Real.norm_eq_abs,integral_const_mul,Threshold.beta_weight_mass] at h
  change |average R d-average R e| ≤ _
  exact h.trans_eq (by unfold k; ring)

theorem average_lower (R : ℝ → ℝ) (hR : Measurable R) (D d η : ℝ)
    (hd : d ∈ Icc (0:ℝ) D) (hd' : 0 < d)
    (C : ℝ≥0) (hC : LipschitzOnWith C R (Icc (0:ℝ) (D/4)))
    (hη : ∀ t ∈ Ioo (0:ℝ) (D/4), η ≤ R t) :
    η*(4/3) ≤ average R d := by
  have h₁ := average_integrable R hR D d C hC hd
  have h := setIntegral_mono_on (Threshold.beta_weight_integrable.const_mul η) h₁
    measurableSet_Ioo (fun u hu => by
      have ht : d*u/4 ∈ Ioo (0:ℝ) (D/4) := ⟨div_pos (mul_pos hd' hu.1) (by norm_num),by
        linarith [mul_lt_mul_of_pos_left hu.2 hd',hd.2]⟩
      exact (mul_le_mul_of_nonneg_right (hη _ ht) (beta_nonneg u hu)).trans_eq (mul_comm _ _))
  unfold average
  rwa [integral_const_mul,Threshold.beta_weight_mass] at h

private theorem locally_bounded_product {f g : ℝ → ℝ} {l r : ℝ} {A B : ℝ≥0}
    (hf : LipschitzOnWith A f (Icc l r)) (hg : LipschitzOnWith B g (Icc l r)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fun s => f s*g s) (Icc l r) := by
  obtain ⟨F,hF⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  let F' := max F 0
  let G' := max G 0
  let L := G'*(A:ℝ)+F'*(B:ℝ)
  have hF' : 0 ≤ F' := le_max_right _ _
  have hG' : 0 ≤ G' := le_max_right _ _
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨⟨L,hL⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  simp only [Real.dist_eq]
  have h₁ : |f s-f t| ≤ (A:ℝ)*|s-t| := by simpa only [Real.dist_eq] using hf.dist_le_mul s hs t ht
  have h₂ : |g s-g t| ≤ (B:ℝ)*|s-t| := by simpa only [Real.dist_eq] using hg.dist_le_mul s hs t ht
  have h₃ : |f t| ≤ F' := (by simpa only [Real.norm_eq_abs] using hF t ht : |f t| ≤ F).trans (le_max_left _ _)
  have h₄ : |g s| ≤ G' := (by simpa only [Real.norm_eq_abs] using hG s hs : |g s| ≤ G).trans (le_max_left _ _)
  rw [show f s*g s-f t*g t = (f s-f t)*g s+f t*(g s-g t) by ring]
  calc
    _ ≤ |(f s-f t)*g s|+|f t*(g s-g t)| := abs_add_le _ _
    _ ≤ (A:ℝ)*|s-t| * G'+ F'*((B:ℝ)*|s-t|) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul h₁ h₄ (abs_nonneg _) (by positivity))
        (mul_le_mul h₃ h₂ (abs_nonneg _) hF')
    _ = _ := by
      change (A:ℝ)*|s-t| * G'+F'*((B:ℝ)*|s-t|) = L*|s-t|
      unfold L
      ring

theorem weight_regular (R : ℝ → ℝ) (hR : Measurable R)
    (s₀ s₁ l r : ℝ) (hs₀ : 0 < s₀) (hl : s₀ < l) (hr : r < s₁)
    (C : ℝ≥0) (hC : LipschitzOnWith C R (Icc (0:ℝ) ((s₁-s₀)/4))) :
    ∃ L : ℝ≥0, LipschitzOnWith L (weight R s₀) (Icc l r) := by
  let c := fun s : ℝ => Real.sqrt s*(s-s₀)*Real.sqrt (s-s₀)/(8*s)
  have hc : ContDiffOn ℝ 1 c (Icc l r) := by
    intro s hs
    have hs' : 0 < s := hs₀.trans (hl.trans_le hs.1)
    have hδ : 0 < s-s₀ := sub_pos.mpr (hl.trans_le hs.1)
    have h₀ : ContDiffAt ℝ 1 (fun u : ℝ => u-s₀) s := contDiffAt_id.sub contDiffAt_const
    have h₁ := (Real.contDiffAt_sqrt (n:=1) hs'.ne').mul h₀
    have h₂ := h₁.mul (h₀.sqrt hδ.ne')
    exact (h₂.div (contDiffAt_const.mul contDiffAt_id)
      (show (8:ℝ)*s ≠ 0 by positivity)).contDiffWithinAt
  obtain ⟨A,hA⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hId : LipschitzOnWith 1 (fun s : ℝ => s-s₀) (Icc l r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s _ t _
    simp [Real.dist_eq]
  have hAvg := average_lipschitz R hR (s₁-s₀) C hC
  have hmap : MapsTo (fun s : ℝ => s-s₀) (Icc l r) (Icc 0 (s₁-s₀)) := fun s hs =>
    ⟨sub_nonneg.mpr (hl.le.trans hs.1),sub_le_sub_right (hs.2.trans hr.le) _⟩
  exact locally_bounded_product hA (hAvg.comp hId hmap)

theorem density_positive (R : ℝ → ℝ) (hR : Measurable R) (s₀ s₁ s η : ℝ)
    (hs₀ : 0 < s₀) (hs : s ∈ Ioo s₀ s₁) (hη₀ : 0 < η)
    (C : ℝ≥0) (hC : LipschitzOnWith C R (Icc (0:ℝ) ((s₁-s₀)/4)))
    (hη : ∀ t ∈ Ioo (0:ℝ) ((s₁-s₀)/4), η ≤ R t) :
    0 < density R s₀ s := by
  have h := average_lower R hR (s₁-s₀) (s-s₀) η
    ⟨sub_nonneg.mpr hs.1.le,sub_le_sub_right hs.2.le _⟩ (sub_pos.mpr hs.1) C hC hη
  have hpos : 0 < average R (s-s₀) := (by positivity : 0 < η*(4/3)).trans_le h
  have hs' := hs₀.trans hs.1
  have hd' := sub_pos.mpr hs.1
  unfold density weight
  positivity

#print axioms density_normalization
#print axioms average_lipschitz
#print axioms weight_regular
#print axioms density_positive

end
end SAQG.Release.FirstBandProfile
