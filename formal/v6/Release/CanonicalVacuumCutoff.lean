import Release.FourDimensional

/-! §35, 9264–9280. The original coefficient c(meᵗ)(K(meᵗ)/t)²/F²
must not be assumed bounded as t→0⁺. Choose a genuine finite positive
log cutoff from the *large*-t limit. Above it the coefficient and
physical density are unchanged, and the omitted original low spectrum
is bounded directly by m₀ B₀. -/
namespace SAQG.Release.CanonicalVacuumCutoff
open MeasureTheory Set Filter Vacuum SpectralMass RecordResolvent Trace FourDimensional
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

theorem exact_cutoff_high_part (ρ c K : ℝ→ℝ) (m F C₀ cInf : ℝ)
    (hm : 0<m) (hF : 0<F)
    (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0≤ρ s) (hρI : IntegrableOn ρ (Ici 0))
    (hcM : Measurable c) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto c atTop (𝓝 cInf))
    (hTail : ∀ s>m, ρ s=c s*(K s/(F*s))^2) :
    ∃ m₀>m,
      Tendsto (fun L : ℝ => highCut ρ m₀ (m*Real.exp L)/L^3) atTop
        (𝓝 (cInf*C₀^2/(3*F^2))) ∧
      ∀ z>0, 0≤lowCut ρ m₀ z ∧ lowCut ρ m₀ z≤m₀*B₀ ρ := by
  have hp : Tendsto (fun t : ℝ => m*Real.exp t) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hm
  have hCoeff : Tendsto (profileCoefficient c K m F) atTop (𝓝 (cInf*C₀^2/F^2)) :=
    ((hc.comp hp).mul (hK.pow 2)).div_const _
  let B := |cInf*C₀^2/F^2|+1
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hCoeff.abs.eventually_le_const (show _<B by dsimp [B]; linarith))
  let t₀ := max a (1:ℝ)
  let m₀ := m*Real.exp t₀
  have ht₀ : 0<t₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hm₀ : m<m₀ := by
    have he : 1<Real.exp t₀ := Real.one_lt_exp_iff.mpr ht₀
    simpa only [mul_one] using mul_lt_mul_of_pos_left he hm
  let cCut := (Ioi m₀).indicator c
  have hM : Measurable cCut := hcM.indicator measurableSet_Ioi
  have hCL : Tendsto cCut atTop (𝓝 cInf) := hc.congr'
    ((eventually_gt_atTop m₀).mono fun _ hs => (indicator_of_mem hs _).symm)
  have hB (t : ℝ) (_ht : 0<t) : |profileCoefficient cCut K m F t|≤B := by
    by_cases hs : m*Real.exp t∈Ioi m₀
    · have hs' : m*Real.exp t₀ < m*Real.exp t := hs
      have he : t₀<t := by
        apply Real.exp_lt_exp.mp
        by_contra! hrev
        exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hrev hm.le)) hs'
      simpa only [profileCoefficient,cCut,indicator_of_mem hs] using
        (ha t ((le_max_left _ _).trans he.le))
    · simp only [profileCoefficient,cCut,indicator_of_notMem hs,zero_mul,zero_div,abs_zero]
      dsimp [B]
      positivity
  have hU := actual_supported_tail cCut K m F C₀ cInf B hm hF hM hKM hK hCL hB
  refine ⟨m₀,hm₀,?_,fun z hz=>bounded_low_part hmρ hρ hρI m₀ z (hm.trans hm₀) hz⟩
  apply hU.congr
  intro L
  congr 1
  unfold highCut
  have he : (fun s : ℝ => s*(m*Real.exp L)/(s+m*Real.exp L) *
      (cCut s*(K s/(F*s))^2)) = (Ioi m₀).indicator (cutDensity ρ (m*Real.exp L)) := by
    funext s
    by_cases hs : s∈Ioi m₀
    · dsimp only [cCut]
      rw [indicator_of_mem hs,indicator_of_mem hs,cutDensity,hTail s (hm₀.trans hs)]
    · simp [cCut,hs]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hm₀.le)]

theorem exact_cutoff_full_part (ρ c K : ℝ→ℝ) (m F C₀ cInf : ℝ)
    (hm : 0<m) (hF : 0<F)
    (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0≤ρ s) (hρI : IntegrableOn ρ (Ici 0))
    (hcM : Measurable c) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto c atTop (𝓝 cInf))
    (hTail : ∀ s>m, ρ s=c s*(K s/(F*s))^2) :
    Tendsto (fun L : ℝ => (m*Real.exp L)*(B₀ ρ-(m*Real.exp L)*V ρ (m*Real.exp L))/L^3)
      atTop (𝓝 (cInf*C₀^2/(3*F^2))) := by
  obtain ⟨m₀,hm₀,hHi,hLow⟩ := exact_cutoff_high_part ρ c K m F C₀ cInf hm hF hmρ hρ hρI
    hcM hKM hK hc hTail
  have hMajor : Tendsto (fun L : ℝ => (m₀*B₀ ρ)/L^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (3:ℕ)≠0))
  have hLo : Tendsto (fun L : ℝ => lowCut ρ m₀ (m*Real.exp L)/L^3) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hMajor ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      exact div_nonneg (hLow _ (by positivity)).1 (pow_nonneg hL.le _)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      exact div_le_div_of_nonneg_right (hLow _ (by positivity)).2 (pow_nonneg hL.le _)
  have h := hLo.add hHi
  rw [zero_add] at h
  apply h.congr
  intro L
  rw [cut_partition hmρ hρ hρI m₀ _ (hm.trans hm₀) (by positivity),add_div]

theorem canonical_vacuum_without_origin_envelope (ν : Measure ℝ) (ρ c K : ℝ→ℝ)
    (m F χ C₀ cInf η τ q : ℝ)
    (hm : 0<m) (hF : 0<F) (hχ : 0<χ) (hκ : 0<1-χ*B₀ ρ)
    (hcInf : 0<cInf) (hC₀ : C₀≠0)
    (hmρ : Measurable ρ) (hρ : ∀ s≥0, 0≤ρ s) (hρI : IntegrableOn ρ (Ici 0))
    (hcM : Measurable c) (hKM : Measurable K)
    (hK : Tendsto (fun t : ℝ => K (m*Real.exp t)/t) atTop (𝓝 C₀))
    (hc : Tendsto c atTop (𝓝 cInf))
    (hTail : ∀ s>m, ρ s=c s*(K s/(F*s))^2)
    (hτ : 0≤τ) (hν : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) ν)
    (hq : 0≤q) :
    let D := fun z : ℝ => (1+(offset ν η τ z-χ*z)*V ρ z)/(1-χ*B₀ ρ)
    (Tendsto (fun L : ℝ => (m*Real.exp L)*(B₀ ρ-(m*Real.exp L)*V ρ (m*Real.exp L))/L^3)
      atTop (𝓝 (cInf*C₀^2/(3*F^2)))) ∧
    (Tendsto (fun L : ℝ => m*Real.exp L * Real.log (D (m*Real.exp L))/L^3)
      atTop (𝓝 (χ*(cInf*C₀^2/(3*F^2))/(1-χ*B₀ ρ)))) ∧
    ¬ IntegrableOn (fun p : Momentum => Real.log (D (‖p‖^2))) {p | q<‖p‖^2} := by
  intro D
  let U := fun z : ℝ => z*(B₀ ρ-z*V ρ z)
  let rem := fun L : ℝ => offset ν η τ (m*Real.exp L)*((m*Real.exp L)*V ρ (m*Real.exp L))
  let κ := 1-χ*B₀ ρ
  have hU := exact_cutoff_full_part ρ c K m F C₀ cInf hm hF hmρ hρ hρI hcM hKM hK hc hTail
  have hRem : ∀ᶠ L : ℝ in atTop, |rem L|≤finiteOffsetBound ν η τ*B₀ ρ := by
    apply Eventually.of_forall
    intro L
    have hz : 0<m*Real.exp L := by positivity
    have ho := offset_is_bounded ν η τ _ hτ hz.le hν
    obtain ⟨hvn,hvu⟩ := bounded_zV hmρ hρ hρI _ hz
    dsimp only [rem]
    rw [abs_mul,abs_of_nonneg hvn]
    exact mul_le_mul ho hvu hvn ((abs_nonneg _).trans ho)
  have hD := determinant_from_spectral_tail (fun L => D (m*Real.exp L))
    (fun L => U (m*Real.exp L)) rem χ κ m (cInf*C₀^2/(3*F^2))
    (finiteOffsetBound ν η τ*B₀ ρ) hκ hm hU hRem
    (Eventually.of_forall fun L => by
      have hz : 0<m*Real.exp L := by positivity
      dsimp [D,U,rem]
      rw [show offset ν η τ (m*Real.exp L)-χ*(m*Real.exp L) =
          -χ*(m*Real.exp L)+offset ν η τ (m*Real.exp L) by ring]
      exact determinant_ratio_exact _ _ _ _ _ _ rfl hκ hz)
  have hc0 : 0<χ*(cInf*C₀^2/(3*F^2))/κ :=
    div_pos (mul_pos hχ (div_pos (mul_pos hcInf (sq_pos_of_ne_zero hC₀)) (by positivity))) hκ
  refine ⟨hU,determinant_log_asymptotic (fun L => D (m*Real.exp L)) m _ hm hc0 hD,?_⟩
  intro h
  exact trace_not_integrable D m _ q hm hc0 hD
    ((radial_tail_integrable_iff (fun z => Real.log (D z)) q hq).mp h)

#print axioms exact_cutoff_high_part
#print axioms exact_cutoff_full_part
#print axioms canonical_vacuum_without_origin_envelope
end
end SAQG.Release.CanonicalVacuumCutoff
