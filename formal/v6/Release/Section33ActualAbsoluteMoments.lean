import Release.Section33ActualCutCompact
import Release.Section33ActualSignedHighCut
import Release.Section33QuarticMoments

/-! Actual finite absolute moments for the signed cubic density, including
the lowest edge. Bounds use the true compact clamped extension and the
matching quartic high boundary, not a bound imposed on the measured density. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Complex
open scoped ENNReal Topology
namespace SAQG.Release.Section33
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Release.HalfLineOptical SAQG.Release.RecordBandOptics
open SAQG.Release.MeasuredTimelike SAQG.Release.MeasuredAllTimelike
open SAQG.Release.MeasuredOpticalFromRegularity SAQG.Release.MeasuredRealBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem actual_cut_coupling_tendsTo_zero (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let p := clampedRepresentative S x a b
    let lo := 4*lowest S x
    Tendsto (fun s=>tidalCoupling F s (fixedLip p M lo s)) atTop (𝓝 0) := by
  intro Q F p lo
  let U := MixedKernelLog.ceilingMass S (x+a+b)
  let K := fullLip Q (actualSamples S x a b) U M
  let C := M*a*b/(16*Real.pi^2)
  have G : Tendsto (fun s=>s^4*tidalCoupling F s (K s)/(Real.log s)^2) atTop (𝓝 (-9*C^2/F)) := by
    simpa only [div_one] using
      (original_actual_measured_cubic_tidal_tail S M x a b δ 1 hM hx ha hb hδ hg (by norm_num)).1
  have L : Tendsto (fun s : ℝ=>Real.log s/s) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have H : Tendsto (fun s : ℝ=>(s^2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0) : Tendsto (fun s : ℝ=>s^2) atTop atTop).inv_tendsto_atTop
  have V := (G.mul (L.pow 2)).mul H
  simp only [mul_zero] at V
  apply V.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop lo,eventually_gt_atTop (16*U)] with s s1 hs hd'
  have S0 : 0<s := by linarith
  have L0 : 0<Real.log s := Real.log_pos s1
  have E : fixedLip p M lo s=K s :=
    (actual_fixed_cut_matches_high S M x a b δ s hM hx ha hb hδ hg hv hd hs hd').1
  change (s^4*tidalCoupling F s (K s)/(Real.log s)^2)*(Real.log s/s)^2*(s^2)⁻¹=_
  rw [E]
  field_simp [S0.ne',L0.ne']

private theorem continuous_coupling_on_positive (F lo : ℝ) (hf : F≠0) (hl : 0<lo)
    (K : ℝ→ℂ) (hK : ContinuousOn K (Ici lo)) :
    ContinuousOn (fun s=>tidalCoupling F s (K s)) (Ici lo) ∧
    ContinuousOn (fun s=> -3*((uLip F s (K s))^3).im/Real.pi) (Ici lo) := by
  have hS : Continuous (fun s : ℝ => -(s:ℂ)) := by fun_prop
  have hS₀ (s : ℝ) (hs : s∈Ici lo) : (-(s:ℂ))≠0 :=
    neg_ne_zero.mpr (by exact_mod_cast (hl.trans_le hs).ne')
  have hF₀ : (F:ℂ)≠0 := by exact_mod_cast hf
  have hH : ContinuousOn (fun s=>hLip F s (K s)) (Ici lo) :=
    hK.div (hS.continuousOn.const_mul (F:ℂ)) (fun s hs=>mul_ne_zero hF₀ (hS₀ s hs))
  have hU : ContinuousOn (fun s=>uLip F s (K s)) (Ici lo) :=
    (continuousOn_const.sub hH).div hS.continuousOn hS₀
  have hN := Complex.continuous_normSq.comp_continuousOn hH
  have hR := Complex.continuous_re.comp_continuousOn hU
  have hI := Complex.continuous_im.comp_continuousOn hU
  exact ⟨(hN.const_mul (-3*F)).mul (((hR.pow 2).const_mul 3).sub (hI.pow 2)),
    ((Complex.continuous_im.comp_continuousOn (hU.pow 3)).const_mul (-3)).div_const Real.pi⟩

private theorem integrable_of_upper_lower_cut (f : ℝ→ℝ) (lo R : ℝ) (hm : Measurable f)
    (h0 : ∀ s≤lo, f s=0) (hBound : ∃ B, ∀ s∈Ioc lo R, |f s|≤B)
    (hTail : IntegrableOn f (Ioi R)) : Integrable f := by
  obtain ⟨B,hB⟩ := hBound
  have hB' : IntegrableOn (fun _ : ℝ=>B) (Ioc lo R) :=
    integrableOn_const (by simp)
  have hM : IntegrableOn f (Ioc lo R) := by
    refine hB'.mono' hm.aestronglyMeasurable ?_
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun s hs=>by
      simpa only [Real.norm_eq_abs] using hB s hs)
  have hz : IntegrableOn f (Iic lo) := by
    exact (integrableOn_zero (μ := volume) (s := Iic lo)).congr_fun
      (fun s hs=>(h0 s hs).symm) measurableSet_Iic
  have HU : Iic lo ∪ Ioc lo R ∪ Ioi R = (univ : Set ℝ) := by
    ext s
    simp only [mem_union,mem_Iic,mem_Ioc,mem_Ioi,mem_univ,iff_true]
    by_cases E : s≤lo
    · exact Or.inl (Or.inl E)
    · by_cases H : s≤R
      · exact Or.inl (Or.inr ⟨lt_of_not_ge E,H⟩)
      · exact Or.inr (lt_of_not_ge H)
  simpa only [HU,integrableOn_univ] using (hz.union hM).union hTail

theorem original_actual_cut_moments_absolute (S : SpectralPort ι) (M x a b δ : ℝ)
    (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i,δ≤S.mass i^2) (hv : ∀ i,0<S.w i) (hd : Function.Injective (baseGap S)) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    (∀ k : ℕ, k≤2 → Integrable (fun s : ℝ=>s^k*actualSignedCutWeight S F M x a b s)) ∧
      Integrable (squareCutWeight S F M x a b) := by
  intro Q F
  let lo := 4*lowest S x
  let p := clampedRepresentative S x a b
  let K := fun s=>pairLipValue p M s (lo/8)
  let g := fun s=>tidalCoupling F s (fixedLip p M lo s)
  let q := actualSignedCutWeight S F M x a b
  let v := squareCutWeight S F M x a b
  let gb := fun s=>tidalCoupling F s (K s)
  let qb := fun s=> -3*((uLip F s (K s))^3).im/Real.pi
  have hF : 0<F := (MixedInverse.physical_mixed_pair_released S M x a b δ hM hx ha hb hδ hg).1
  have hlo : 0<lo := by
    unfold lo
    rw [lowest_eq S x hx]
    positivity [(loadedPort S x hx).positive (firstIndex S x hx)]
  have H := original_actual_clamped_compact_cut_continuous S M x a b δ hM hx ha hb hδ hg hv hd
  obtain ⟨G,Qb⟩ := continuous_coupling_on_positive F lo hF.ne' hlo K H.1
  have eqG (s : ℝ) (hs : lo<s) : g s=gb s :=
    congrArg (tidalCoupling F s) ((H.2 s hs).symm)
  have eqQ (s : ℝ) (hs : lo<s) : q s=qb s := by
    have E : q s = -3*((uLip F s (fixedLip p M lo s))^3).im/Real.pi :=
      (original_actual_cubic_signed_cut_at_physical_lip S M x a b δ s hM hx ha hb hδ hg hv hd hs).2
    change _ = -3*((uLip F s (K s))^3).im/Real.pi
    have Kmatch : K s=fixedLip p M lo s := H.2 s hs
    rwa [Kmatch]
  have hqM : Measurable q := actualSignedCutWeight_measurable S F M x a b
  have hvM : Measurable v := actual_squareCutWeight_measurable S F M x a b
  have high := original_actual_signed_cut_high_coefficient S M x a b δ 1 hM hx ha hb hδ hg hv hd (by norm_num)
  obtain ⟨T,_,hT⟩ := finite_high_moments_of_quartic_density q _ hqM high
  have hG0 : Tendsto g atTop (𝓝 0) := actual_cut_coupling_tendsTo_zero S M x a b δ hM hx ha hb hδ hg hv hd
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hG0.abs.eventually_le_const (by norm_num : |(0:ℝ)|<1))
  let R := max T A
  have hRT : Ioi R⊆Ioi T := Ioi_subset_Ioi (le_max_left T A)
  have onCompact {f fb : ℝ→ℝ} (hf : ContinuousOn fb (Ici lo))
      (hEq : ∀ s, lo<s → f s=fb s) : ∃ B, ∀ s∈Ioc lo R, |f s|≤B := by
    have hfc : ContinuousOn fb (Icc lo R) := hf.mono (fun _ hs=>hs.1)
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    exact ⟨B,fun s hs=>by simpa only [hEq s hs.1,Real.norm_eq_abs] using hB s ⟨hs.1.le,hs.2⟩⟩
  refine ⟨?_,?_⟩
  · intro k hk
    apply integrable_of_upper_lower_cut _ lo R ((measurable_id.pow_const k).mul hqM)
    · intro s hs
      change s^k*q s=0
      have q0 : q s=0 := (actual_cut_combination_zero_below S F M x a b s hs).1
      rw [q0,mul_zero]
    · exact onCompact (continuousOn_id.pow k |>.mul Qb)
        (fun s hs=>congrArg (fun t=>s^k*t) (eqQ s hs))
    · exact (hT k hk).mono_set hRT
  · apply integrable_of_upper_lower_cut _ lo R hvM
    · exact fun s hs=>(actual_cut_combination_zero_below S F M x a b s hs).2
    · exact onCompact (G.mul Qb) (fun s hs=>show g s*q s=gb s*qb s by rw [eqQ s hs,eqG s hs])
    · have hQi : IntegrableOn q (Ioi R) := by simpa using (hT 0 (by decide)).mono_set hRT
      refine Integrable.mono hQi hvM.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      have hG1 := hA s ((le_max_right T A).trans (mem_Ioi.mp hs).le)
      change |g s|≤1 at hG1
      change ‖g s*q s‖≤‖q s‖
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hG1

#print axioms actual_cut_coupling_tendsTo_zero
#print axioms original_actual_cut_moments_absolute
end SAQG.Release.Section33
