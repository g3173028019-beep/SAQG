import Dynamics.PairSpectrum

/-! The actual unequal-mass density (dsp:unequal), via two changes of
variables separated by the unique minimum of the pair pole. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Interval Topology
namespace SAQG.Full.Dynamics

def pairCenter (m n : ℝ) := m/(m+n)
def pairDiscriminant (m n s : ℝ) := (s-(m+n)^2)*(s-(m-n)^2)
def pairPoleSlope (m n u : ℝ) := (n/(1-u))^2-(m/u)^2

theorem pairPole_split (m n u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    pairPole m n u = m^2/u+n^2/(1-u) := by
  have h1 := hu.1.ne'
  have h2 : 1-u ≠ 0 := by linarith [hu.2]
  unfold pairPole pairParameter mix parameterFraction
  field_simp

theorem pair_pole_derivative (m n u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (pairPole m n) (pairPoleSlope m n u) u := by
  have h1 : u ≠ 0 := hu.1.ne'
  have h2 : 1-u ≠ 0 := by linarith [hu.2]
  have H1 : HasDerivAt (fun u : ℝ => m^2/u) (-(m/u)^2) u := by
    convert ((hasDerivAt_id u).inv h1).const_mul (m^2) using 1
    · funext t; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv,mul_pow,inv_pow]
  have H2 : HasDerivAt (fun u : ℝ => n^2/(1-u)) ((n/(1-u))^2) u := by
    convert (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).inv h2).const_mul (n^2) using 1
    · funext t; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv,mul_pow,inv_pow]
  have H := H1.add H2
  change HasDerivAt _ (pairPoleSlope m n u) u
  rw [pairPoleSlope, sub_eq_add_neg,add_comm]
  refine H.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
  exact pairPole_split m n t ht

theorem pair_pole_slope_neg (m n u : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hu : u ∈ Ioo (0:ℝ) 1) (h : u < pairCenter m n) :
    pairPoleSlope m n u < 0 := by
  have hp : 0 < m+n := by positivity
  have h2 : 0 < 1-u := by linarith [hu.2]
  have H : n/(1-u)<m/u := (div_lt_div_iff₀ h2 hu.1).2 (by
    unfold pairCenter at h
    have h' := (lt_div_iff₀ hp).1 h
    nlinarith)
  have H' := pow_lt_pow_left₀ H (div_nonneg hn.le h2.le) (by norm_num : 2 ≠ 0)
  unfold pairPoleSlope
  linarith

theorem pair_pole_slope_pos (m n u : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hu : u ∈ Ioo (0:ℝ) 1) (h : pairCenter m n < u) :
    0 < pairPoleSlope m n u := by
  have hp : 0 < m+n := by positivity
  have h2 : 0 < 1-u := by linarith [hu.2]
  have H : m/u<n/(1-u) := (div_lt_div_iff₀ hu.1 h2).2 (by
    unfold pairCenter at h
    have h' := (div_lt_iff₀ hp).1 h
    nlinarith)
  have H' := pow_lt_pow_left₀ H (div_nonneg hm.le hu.1.le) (by norm_num : 2 ≠ 0)
  unfold pairPoleSlope
  linarith

theorem pair_pole_Jacobian (m n u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    Real.sqrt (pairDiscriminant m n (pairPole m n u)) =
      parameterFraction u * |pairPoleSlope m n u| := by
  have h1 := hu.1.ne'
  have h2 : 1-u ≠ 0 := by linarith [hu.2]
  have h : pairDiscriminant m n (pairPole m n u) =
      (parameterFraction u*pairPoleSlope m n u)^2 := by
    rw [pairPole_split m n u hu]
    unfold pairDiscriminant parameterFraction pairPoleSlope
    field_simp
    ring
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg]
  unfold parameterFraction
  exact mul_nonneg hu.1.le (by linarith [hu.2])

theorem pair_pole_continuousOn (m n : ℝ) : ContinuousOn (pairPole m n) (Ioo (0:ℝ) 1) :=
  fun u hu => (pair_pole_derivative m n u hu).continuousAt.continuousWithinAt

theorem pair_pole_strict_left (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    StrictAntiOn (pairPole m n) (Ioc 0 (pairCenter m n)) := by
  have hC := (pairPole_threshold_attained m n hm hn).1
  have T : Ioc (0:ℝ) (pairCenter m n) ⊆ Ioo 0 1 := fun _ h =>
    ⟨h.1,h.2.trans_lt hC.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ((pair_pole_continuousOn m n).mono T) ?_
  intro x hx
  rw [interior_Ioc] at hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := T ⟨hx.1,hx.2.le⟩
  rw [(pair_pole_derivative m n x hx').deriv]
  exact pair_pole_slope_neg m n x hm hn hx' hx.2

theorem pair_pole_strict_right (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    StrictMonoOn (pairPole m n) (Ico (pairCenter m n) 1) := by
  have hC := (pairPole_threshold_attained m n hm hn).1
  have T : Ico (pairCenter m n) 1 ⊆ Ioo (0:ℝ) 1 := fun _ h =>
    ⟨hC.1.trans_le h.1,h.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) ((pair_pole_continuousOn m n).mono T) ?_
  intro x hx
  rw [interior_Ico] at hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := T ⟨hx.1.le,hx.2⟩
  rw [(pair_pole_derivative m n x hx').deriv]
  exact pair_pole_slope_pos m n x hm hn hx' hx.1

theorem pair_pole_image_left (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    pairPole m n '' Ioo 0 (pairCenter m n) = Ioi ((m+n)^2) := by
  have attest := pairPole_threshold_attained m n hm hn
  have hC : pairCenter m n ∈ Ioo (0:ℝ) 1 := attest.1
  have hCE : pairPole m n (pairCenter m n) = (m+n)^2 := attest.2
  have hmono := pair_pole_strict_left m n hm hn
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [← hCE]
    exact hmono ⟨hx.1,hx.2.le⟩ ⟨hC.1,le_rfl⟩ hx.2
  · intro s hs
    have hp : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs
    let e := min (pairCenter m n/2) (m^2/(2*s))
    have hep : 0 < e := lt_min (by linarith [hC.1]) (by positivity)
    have heC : e < pairCenter m n :=
      (min_le_left _ _).trans_lt (by linarith [hC.1])
    have hb : s < pairPole m n e := by
      have he1 : e ∈ Ioo (0:ℝ) 1 := ⟨hep, heC.trans hC.2⟩
      rw [pairPole_split m n e he1]
      have hh := (le_div_iff₀ (show 0 < 2*s by positivity)).1
        (show e ≤ m^2/(2*s) from min_le_right _ _)
      have H : 2*s ≤ m^2/e := (le_div_iff₀ hep).2 (by linarith [mul_comm (2*s) e])
      have Hn : 0 < n^2/(1-e) := div_pos (by positivity) (by linarith [he1.2])
      linarith
    have heCont : ContinuousOn (pairPole m n) (Icc e (pairCenter m n)) :=
      (pair_pole_continuousOn m n).mono (fun x hx => ⟨hep.trans_le hx.1,hx.2.trans_lt hC.2⟩)
    have HH := intermediate_value_Ioo' heC.le heCont
      (show s ∈ Ioo (pairPole m n (pairCenter m n)) (pairPole m n e) from ⟨hCE.symm ▸ hs,hb⟩)
    obtain ⟨u,hu,rfl⟩ := HH
    exact ⟨u,⟨hep.trans hu.1,hu.2⟩,rfl⟩

theorem pair_pole_reflection (m n u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    pairPole n m (1-u) = pairPole m n u := by
  have h : (1-u) ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  rw [pairPole_split n m _ h, pairPole_split m n _ hu,sub_sub_cancel,add_comm]

theorem pair_center_reflection (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    pairCenter n m = 1-pairCenter m n := by
  unfold pairCenter
  have hh : m+n ≠ 0 := (by positivity : 0 < m+n).ne'
  rw [add_comm n m]
  field_simp
  ring

theorem pair_pole_image_right (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    pairPole m n '' Ioo (pairCenter m n) 1 = Ioi ((m+n)^2) := by
  have hC := (pairPole_threshold_attained m n hm hn).1
  have hC' := (pairPole_threshold_attained n m hn hm).1
  have hs := pair_center_reflection m n hm hn
  have hi : pairPole m n '' Ioo (pairCenter m n) 1 =
      pairPole n m '' Ioo 0 (pairCenter n m) := by
    ext s
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hC.1.trans hu.1,hu.2⟩
      refine ⟨1-u,⟨by linarith [hu.2],?_⟩,pair_pole_reflection m n u hu'⟩
      rw [hs]; linarith [hu.1]
    · rintro ⟨u,hu,rfl⟩
      have hu' : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans hC'.2⟩
      refine ⟨1-u,⟨?_,by linarith [hu.1]⟩,pair_pole_reflection n m u hu'⟩
      rw [hs] at hu
      linarith [hu.2]
  rw [hi,pair_pole_image_left n m hn hm,add_comm]

/-- One branch contributes half of the total density. Its target interval
is handled explicitly by the restricted Lebesgue measure below. -/
def oneBranchPairDensity (m n W s : ℝ) : ENNReal :=
  ENNReal.ofReal (W/(s*Real.sqrt (pairDiscriminant m n s)))

theorem one_branch_pair_density_measurable (m n W : ℝ) :
    Measurable (oneBranchPairDensity m n W) := by
  unfold oneBranchPairDensity pairDiscriminant
  fun_prop

theorem branch_jacobian_exact (m n W u : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hu : u ∈ Ioo (0:ℝ) 1) (hs : pairPoleSlope m n u ≠ 0) :
    ENNReal.ofReal |pairPoleSlope m n u| * oneBranchPairDensity m n W (pairPole m n u) =
      pairWeightDensity m n W u := by
  unfold oneBranchPairDensity pairWeightDensity
  rw [← ENNReal.ofReal_mul (abs_nonneg _),pair_pole_Jacobian m n u hu]
  congr 1
  have hf : 0 < parameterFraction u := by
    unfold parameterFraction
    exact mul_pos hu.1 (by linarith [hu.2])
  have hL : 0 < pairParameter m n u := mix_pos _ _ _ (by positivity) (by positivity) ⟨hu.1.le,hu.2.le⟩
  have hE : pairPole m n u*parameterFraction u = pairParameter m n u :=
    div_mul_cancel₀ _ hf.ne'
  rw [← mul_assoc,hE]
  field_simp [hL.ne',abs_ne_zero.2 hs]

theorem branch_density_integral (m n W : ℝ) (hm : 0 < m) (hn : 0 < n)
    (E : Set ℝ) (hE : MeasurableSet E) (hE' : E ⊆ Ioo 0 1)
    (hInj : InjOn (pairPole m n) E)
    (hImage : pairPole m n '' E = Ioi ((m+n)^2))
    (hSlope : ∀ u ∈ E, pairPoleSlope m n u ≠ 0) (g : ℝ → ENNReal) :
    (∫⁻ u in E, pairWeightDensity m n W u*g (pairPole m n u)) =
      ∫⁻ s in Ioi ((m+n)^2), oneBranchPairDensity m n W s*g s := by
  rw [← hImage, lintegral_image_eq_lintegral_abs_deriv_mul hE
    (fun u hu => (pair_pole_derivative m n u (hE' hu)).hasDerivWithinAt) hInj]
  apply setLIntegral_congr_fun hE
  intro u hu
  dsimp only
  rw [← mul_assoc,branch_jacobian_exact m n W u hm hn (hE' hu) (hSlope u hu)]

/-- The full two-branch pushforward density, with no unresolved Jacobian,
fitted coefficient, or unaccounted mass at the pair threshold. -/
theorem pair_spectrum_density (m n W : ℝ) (hm : 0 < m) (hn : 0 < n) :
    pairSpectrumMeasure m n W =
      (volume.restrict (Ioi ((m+n)^2))).withDensity (fun s => 2*oneBranchPairDensity m n W s) := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  let g : ℝ → ENNReal := A.indicator 1
  have hG : Measurable g := measurable_const.indicator hA
  change (∫⁻ s, g s ∂pairSpectrumMeasure m n W) =
    ∫⁻ s, g s ∂(volume.restrict (Ioi ((m+n)^2))).withDensity (fun s => 2*oneBranchPairDensity m n W s)
  unfold pairSpectrumMeasure pairParameterMass
  have hGM : Measurable (fun u => g (pairPole m n u)) := hG.comp (pair_pole_measurable m n)
  rw [lintegral_map hG (pair_pole_measurable m n),
    lintegral_withDensity_eq_lintegral_mul _ (pair_density_measurable m n W) hGM]
  have hD := one_branch_pair_density_measurable m n W
  have hDD : Measurable (fun s => 2*oneBranchPairDensity m n W s) := measurable_const.mul hD
  rw [lintegral_withDensity_eq_lintegral_mul _ hDD hG]
  let E₁ := Ioo 0 (pairCenter m n)
  let E₂ := Ioo (pairCenter m n) 1
  have hC := (pairPole_threshold_attained m n hm hn).1
  have hE : Ioc (0:ℝ) 1 =ᵐ[(volume : Measure ℝ)] E₁ ∪ E₂ := by
    filter_upwards [(volume : Measure ℝ).ae_ne (1:ℝ), (volume : Measure ℝ).ae_ne (pairCenter m n)] with u h1 h2
    change u ∈ Ioc (0:ℝ) 1 ↔ u ∈ E₁ ∨ u ∈ E₂
    constructor
    · intro hu
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inl ⟨hu.1,h⟩
      · exact Or.inr ⟨h,lt_of_le_of_ne hu.2 h1⟩
    · rintro (hl|hr)
      · exact ⟨hl.1,hl.2.le.trans hC.2.le⟩
      · exact ⟨hC.1.trans hr.1,hr.2.le⟩
  have hDis : Disjoint E₁ E₂ := disjoint_left.2 (fun u hu hv => (not_lt_of_gt hv.1) hu.2)
  have hb₁ : E₁ ⊆ Ioo (0:ℝ) 1 := fun _ hu => ⟨hu.1,hu.2.trans hC.2⟩
  have hb₂ : E₂ ⊆ Ioo (0:ℝ) 1 := fun _ hu => ⟨hC.1.trans hu.1,hu.2⟩
  have hLe1 : E₁ ⊆ Ioc (0:ℝ) (pairCenter m n) := fun _ h => ⟨h.1,h.2.le⟩
  have hLe2 : E₂ ⊆ Ico (pairCenter m n) (1:ℝ) := fun _ h => ⟨h.1.le,h.2⟩
  have hL := branch_density_integral m n W hm hn E₁ measurableSet_Ioo hb₁
    ((pair_pole_strict_left m n hm hn).injOn.mono hLe1)
    (pair_pole_image_left m n hm hn)
    (fun u hu => (pair_pole_slope_neg m n u hm hn (hb₁ hu) hu.2).ne) g
  have hR := branch_density_integral m n W hm hn E₂ measurableSet_Ioo hb₂
    ((pair_pole_strict_right m n hm hn).injOn.mono hLe2)
    (pair_pole_image_right m n hm hn)
    (fun u hu => (pair_pole_slope_pos m n u hm hn (hb₂ hu) hu.1).ne') g
  unfold parameterMeasure
  rw [Measure.restrict_congr_set hE,lintegral_union (measurableSet_Ioo : MeasurableSet E₂) hDis]
  simp only [Pi.mul_apply]
  rw [hL,hR]
  simp_rw [two_mul,add_mul]
  have hDG : Measurable (fun s => oneBranchPairDensity m n W s*g s) := hD.mul hG
  rw [lintegral_add_left hDG]

/-- In the convention dμ=ρ/(2πs²) ds, multiply the two-branch density
by 2πs². Setting W=c_M w_ij gives exactly equation dsp:unequal. -/
theorem clamped_pair_density (m n W s : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hW : 0 ≤ W) (hs : (m+n)^2 < s) :
    2*Real.pi*s^2*(2*oneBranchPairDensity m n W s).toReal =
      4*Real.pi*W*s/Real.sqrt (pairDiscriminant m n s) := by
  have hpos : 0 < s := (sq_nonneg (m+n)).trans_lt hs
  have ht : (m-n)^2 < s := by nlinarith [mul_pos hm hn]
  have hsq : 0 < Real.sqrt (pairDiscriminant m n s) := Real.sqrt_pos.2
    (mul_pos (sub_pos.2 hs) (sub_pos.2 ht))
  unfold oneBranchPairDensity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ W/(s*Real.sqrt (pairDiscriminant m n s)))]
  norm_num
  field_simp [hsq.ne']
  ring

#print axioms pair_spectrum_density
#print axioms clamped_pair_density
end SAQG.Full.Dynamics
