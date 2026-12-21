import Release.ReleasedMeasureUnique

/-! On a zero-mass positive-energy open interval of the same released
measure, the massless-separated response has an actual real Stieltjes
trace. The pole makes the trace strictly increasing. -/
namespace SAQG.Release.ReleasedGapRealTrace
open MeasureTheory Set Filter SAQG.Full.Dynamics
open SAQG.Release.MeasuredTimelike SAQG.Release.ReleasedMeasureUnique
open SAQG.Release.ReleasedAnalyticIdentity
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000

def realReleasedGapTrace (N : Measure ℝ) (F s : ℝ) : ℝ :=
  -(F*s)⁻¹ + ∫ y, (y-s)⁻¹ ∂N

private theorem ae_outside_open {N : Measure ℝ} {l r : ℝ} (h : N (Ioo l r)=0) :
    ∀ᵐ y ∂N, y ∉ Ioo l r := by
  rw [ae_iff]
  have he : {y : ℝ | ¬y∉Ioo l r}=Ioo l r := by ext y; simp
  rwa [he]

private theorem real_boundary_distance (l r s y : ℝ) (hs : s ∈ Ioo l r) (hy : y ∉ Ioo l r) :
    min (s-l) (r-s) ≤ |y-s| := by
  by_cases h : y≤l
  · rw [abs_of_nonpos (by linarith [hs.1])]
    exact (min_le_left _ _).trans (by linarith)
  · have hr : r≤y := le_of_not_gt fun h' => hy ⟨lt_of_not_ge h,h'⟩
    rw [abs_of_nonneg (by linarith [hs.2])]
    exact (min_le_right _ _).trans (by linarith)

private theorem poisson_gap_bound (l r s ε y : ℝ) (hs : s ∈ Ioo l r)
    (hs0 : 0≤s) (hy0 : 0≤y) (hy : y ∉ Ioo l r) :
    ‖(Boundary.denominator s ε y)⁻¹‖ ≤
      (1+(1+s)/min (s-l) (r-s))*(y+1)⁻¹ := by
  let d := min (s-l) (r-s)
  have hd : 0<d := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  have hD : d≤ |y-s| := real_boundary_distance l r s y hs hy
  have hA := hd.trans_le hD
  have hZ : |y-s| ≤ ‖Boundary.denominator s ε y‖ := by
    simpa [Boundary.denominator,Complex.sub_re,Complex.mul_re] using
      Complex.abs_re_le_norm (Boundary.denominator s ε y)
  have H : y+1≤(1+(1+s)/d)*|y-s| := by
    have h1 : y≤|y-s|+s := by linarith [le_abs_self (y-s)]
    have h2 : 1≤|y-s|/d := (le_div_iff₀ hd).2 (by simpa using hD)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0≤1+s)
    calc
      _ ≤ |y-s|+(1+s) := by linarith
      _ ≤ |y-s|+(1+s)*(|y-s|/d) := by linarith
      _ = _ := by ring
  rw [norm_inv]
  refine (inv_anti₀ hA hZ).trans ?_
  rw [← one_div |y-s|,← div_eq_mul_inv,div_le_div_iff₀ hA (by positivity : 0<y+1)]
  simpa only [one_mul] using H

private theorem actual_inverse_tail (Q : PositiveShearMeasure) (M F : ℝ)
    (N : Measure ℝ) (h : RetardedPresentation Q M F N) :
    Integrable (fun y : ℝ => (y+1)⁻¹) N := by
  have h₁ : (1:ℂ)∈retardedDomain := Or.inl (by norm_num)
  have H := (h.2 1 h₁).1.re
  refine H.congr (ae_of_all _ fun y => ?_)
  change (((y:ℂ)+1)⁻¹).re=(y+1)⁻¹
  push_cast [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv]
  rfl

private theorem real_resolvent_integrable (N : Measure ℝ)
    (hN : ∀ᵐ y ∂N, 0≤y) (hT : Integrable (fun y : ℝ => (y+1)⁻¹) N)
    (l r s : ℝ) (hs : s∈Ioo l r) (hs0 : 0≤s) (hNull : N (Ioo l r)=0) :
    Integrable (fun y => (y-s)⁻¹) N := by
  apply (hT.const_mul (1+(1+s)/min (s-l) (r-s))).mono'
    (show Measurable (fun y : ℝ => (y-s)⁻¹) by fun_prop).aestronglyMeasurable
  filter_upwards [hN,ae_outside_open hNull] with y hy hy'
  have H := poisson_gap_bound l r s 0 y hs hs0 hy hy'
  have h0 : Boundary.denominator s 0 y = ((y-s:ℝ):ℂ) := by simp [Boundary.denominator]
  rw [h0,norm_inv,Complex.norm_real,Real.norm_eq_abs] at H
  simpa only [Real.norm_eq_abs,abs_inv] using H

/-- Within a gap of the same measured N, its actual retarded inverse
has a real boundary value. No assertion of a released RN value is used. -/
theorem actual_real_released_gap_lip (Q : PositiveShearMeasure) (M F : ℝ)
    (hF : 0<F) (N : Measure ℝ) (hN : RetardedPresentation Q M F N)
    (l r s : ℝ) (hs : s ∈ Ioo l r) (hs0 : 0<s) (hNull : N (Ioo l r)=0) :
    Tendsto (fun ε : ℝ => (clampedComplex Q M (Boundary.denominator s ε 0))⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (realReleasedGapTrace N F s : ℂ)) := by
  let W := fun ε y : ℝ => (Boundary.denominator s ε y)⁻¹
  let e := 1+(1+s)/min (s-l) (r-s)
  have hT := actual_inverse_tail Q M F N hN
  have hOutside := ae_outside_open hNull
  have hI : Tendsto (fun ε => ∫ y, W ε y ∂N) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y : ℝ, (↑((y-s)⁻¹):ℂ) ∂N)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => e*(y+1)⁻¹) ?_ ?_
      (hT.const_mul e) ?_
    · exact .of_forall fun ε =>
        (show Measurable (W ε) by unfold W Boundary.denominator; fun_prop).aestronglyMeasurable
    · exact .of_forall fun ε => (hN.1.and hOutside).mono fun y hy =>
        poisson_gap_bound l r s ε y hs hs0.le hy.1 hy.2
    · filter_upwards [hOutside] with y hy
      have hD : ContinuousAt (fun ε => Boundary.denominator s ε y) (0:ℝ) := by
        unfold Boundary.denominator
        fun_prop
      have hn : y-s ≠ 0 := by
        have hp := (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)).trans_le
          (real_boundary_distance l r s y hs hy)
        exact abs_pos.mp hp
      have hz : Boundary.denominator s 0 y ≠ 0 := by
        simpa [Boundary.denominator] using (show (↑(y-s):ℂ) ≠ 0 from by exact_mod_cast hn)
      have H : Tendsto (fun ε => W ε y) (𝓝[>] (0:ℝ)) (𝓝 (W 0 y)) :=
        (hD.inv₀ hz).tendsto.mono_left nhdsWithin_le_nhds
      have hEq : W 0 y = (↑((y-s)⁻¹):ℂ) := by
        unfold W
        rw [show Boundary.denominator s 0 y = ((y-s:ℝ):ℂ) by simp [Boundary.denominator],
          Complex.ofReal_inv]
      rwa [hEq] at H
  rw [integral_complex_ofReal] at hI
  have hD : ContinuousAt (fun ε => (F:ℂ)*Boundary.denominator s ε 0) (0:ℝ) := by
    unfold Boundary.denominator
    fun_prop
  have hz : (F:ℂ)*Boundary.denominator s 0 0 ≠ 0 := by
    simpa [Boundary.denominator] using
      (mul_ne_zero (show (F:ℂ)≠0 by exact_mod_cast hF.ne')
        (neg_ne_zero.mpr (show (s:ℂ)≠0 by exact_mod_cast hs0.ne')))
  have hPole : Tendsto (fun ε => ((F:ℂ)*Boundary.denominator s ε 0)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (↑(-(F*s)⁻¹):ℂ)) := by
    have H := (hD.inv₀ hz).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ))
    have hEq : ((F:ℂ)*Boundary.denominator s 0 0)⁻¹ = (↑(-(F*s)⁻¹):ℂ) := by
      rw [show (F:ℂ)*Boundary.denominator s 0 0 = ((-(F*s):ℝ):ℂ) by
        simp [Boundary.denominator,Complex.ofReal_mul,Complex.ofReal_neg,mul_neg],
        ← Complex.ofReal_inv,inv_neg]
    change Tendsto (fun ε : ℝ => ((F:ℂ)*Boundary.denominator s ε 0)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 (((F:ℂ)*Boundary.denominator s 0 0)⁻¹)) at H
    rwa [hEq] at H
  have hP := hPole.add hI
  apply (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (realReleasedGapTrace N F s : ℂ)) from
    by simpa only [realReleasedGapTrace,Complex.ofReal_add] using hP).congr'
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin] with ε he
  let z := Boundary.denominator s ε 0
  have H := (hN.2 z (timelike_retarded_mem s ε he)).2
  have hShift (y : ℝ) : (y:ℂ)+z = Boundary.denominator s ε y := by
    unfold z Boundary.denominator
    push_cast
    ring
  simpa only [W,hShift,z] using H.symm

/-- Across a zero-mass open interval the regular Stieltjes part is
nondecreasing; the separate massless pole forces strict increase. -/
theorem real_released_gap_strictMono (Q : PositiveShearMeasure) (M F : ℝ)
    (hF : 0<F) (N : Measure ℝ) (hN : RetardedPresentation Q M F N)
    (l r : ℝ) (hl : 0≤l) (hNull : N (Ioo l r)=0) :
    StrictMonoOn (realReleasedGapTrace N F) (Ioo l r) := by
  intro s hs t ht hst
  have hs0 := hl.trans_lt hs.1
  have ht0 := hl.trans_lt ht.1
  have hT := actual_inverse_tail Q M F N hN
  have hIs := real_resolvent_integrable N hN.1 hT l r s hs hs0.le hNull
  have hIt := real_resolvent_integrable N hN.1 hT l r t ht ht0.le hNull
  have hI : (∫ y, (y-s)⁻¹ ∂N)≤∫ y, (y-t)⁻¹ ∂N := by
    apply integral_mono_ae hIs hIt
    filter_upwards [ae_outside_open hNull] with y hy
    have Hs := (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)).trans_le
      (real_boundary_distance l r s y hs hy)
    have Ht := (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).trans_le
      (real_boundary_distance l r t y ht hy)
    have hProd : 0<(y-t)*(y-s) := by
      by_cases h : y≤l
      · exact mul_pos_of_neg_of_neg (by linarith [ht.1]) (by linarith [hs.1])
      · have hh : r≤y := le_of_not_gt fun h' => hy ⟨lt_of_not_ge h,h'⟩
        exact mul_pos (by linarith [ht.2]) (by linarith [hs.2])
    have hEq : (y-t)⁻¹-(y-s)⁻¹ = (t-s)/((y-t)*(y-s)) := by
      field_simp [abs_pos.mp Hs,abs_pos.mp Ht]
      ring
    exact sub_nonneg.mp (by rw [hEq]; exact div_nonneg (sub_nonneg.mpr hst.le) hProd.le)
  have hPole : -(F*s)⁻¹ < -(F*t)⁻¹ := neg_lt_neg ((inv_lt_inv₀ (mul_pos hF ht0)
    (mul_pos hF hs0)).2 (mul_lt_mul_of_pos_left hst hF))
  exact add_lt_add_of_lt_of_le hPole hI

#print axioms actual_real_released_gap_lip
#print axioms real_released_gap_strictMono

end
end SAQG.Release.ReleasedGapRealTrace
