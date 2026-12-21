import Release.CanonicalTransverseTail
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! §35, 9311–9320. Only C⁴ on one radial line, not complex analyticity,
is needed for the obstruction. The left zero jet and right 7/2 term
contradict Taylor's theorem. The squared-amplitude result makes no
assumption on the complex phase of the represented profile. -/
namespace SAQG.Release.CanonicalTransverseC4
open MeasureTheory Set Filter Asymptotics
open SAQG.Release.ProfileThreshold SAQG.Release.CanonicalTransverseTail
open scoped Topology Interval
noncomputable section
set_option maxHeartbeats 800000

theorem left_zero_c4_littleO (f : ℝ→ℝ) (hf : ContDiffAt ℝ 4 f 0)
    (hzero : ∀ t<0, f t=0) :
    f =o[𝓝[>] (0:ℝ)] (fun t : ℝ => t^4) := by
  obtain ⟨u,hu,hfu⟩ := hf.contDiffOn (m:=4) le_rfl (by simp)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hu
  let J := Ioo (-ε) ε
  have hOpen : IsOpen J := isOpen_Ioo
  have hJ0 : (0:ℝ)∈J := ⟨neg_lt_zero.mpr hε,hε⟩
  have hJ : J⊆u := fun t ht => hBall (by
    rw [Metric.mem_ball,dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_lt]
    exact ht)
  have hJs : UniqueDiffOn ℝ J := hOpen.uniqueDiffOn
  have hDiff : ContDiffOn ℝ (4:ℕ) f J := hfu.mono hJ
  have hDeriv (j : ℕ) (hj : j≤4) : ContinuousAt (iteratedDerivWithin j f J) 0 :=
    ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hJs).1 hDiff).1 j hj
      |>.continuousAt (hOpen.mem_nhds hJ0)
  have hJet (j : ℕ) (hj : j≤4) : iteratedDerivWithin j f J 0=0 := by
    have hz : ∀ᶠ t : ℝ in 𝓝[<] (0:ℝ), iteratedDerivWithin j f J t=0 := by
      filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ)),
        nhdsWithin_le_nhds (hOpen.mem_nhds hJ0)] with t ht hJt
      rw [iteratedDerivWithin_of_isOpen hOpen hJt]
      have hnt : Iio (0:ℝ)∈𝓝 t := Iio_mem_nhds (mem_Iio.1 ht)
      have hEq : f =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
        filter_upwards [hnt] with z hz
        exact hzero z (mem_Iio.1 hz)
      rw [hEq.iteratedDeriv_eq j]
      simp
    have hzlim : Tendsto (iteratedDerivWithin j f J) (𝓝[<] (0:ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hz.mono fun _ hz0=>hz0.symm)
    exact tendsto_nhds_unique ((hDeriv j hj).tendsto.mono_left nhdsWithin_le_nhds) hzlim
  have hT (t : ℝ) : taylorWithinEval f 4 J 0 t=0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hJet j (by have h := Finset.mem_range.1 hj; omega),smul_zero]
  have hTay : (fun t : ℝ => f t-taylorWithinEval f 4 J 0 t) =o[𝓝[J] (0:ℝ)]
      (fun t : ℝ => (t-0)^4) := taylor_isLittleO (show Convex ℝ J from convex_Ioo _ _) hJ0 hDiff
  have hh : f =o[𝓝[J] (0:ℝ)] (fun t : ℝ => t^4) := by simpa only [hT,sub_zero] using hTay
  have hjFilter : 𝓝[>] (0:ℝ)≤𝓝[J] (0:ℝ) := by
    rw [nhdsWithin_eq_nhds.mpr (hOpen.mem_nhds hJ0)]
    exact nhdsWithin_le_nhds
  exact hh.mono hjFilter

theorem left_zero_c4_div_seven_halves (f : ℝ→ℝ) (hf : ContDiffAt ℝ 4 f 0)
    (hzero : ∀ t<0, f t=0) :
    Tendsto (fun t : ℝ => f t/t^((7:ℝ)/2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hD := (left_zero_c4_littleO f hf hzero).tendsto_div_nhds_zero
  have hhalf : Tendsto (fun t : ℝ => t^((1:ℝ)/2)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
  have h := hD.mul hhalf
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
  have ht' : 0<t := ht
  have he : t^4=t^((7:ℝ)/2)*t^((1:ℝ)/2) := by
    rw [← Real.rpow_add ht']
    norm_num [Real.rpow_natCast]
  change f t/t^4*t^((1:ℝ)/2)=f t/t^((7:ℝ)/2)
  rw [he]
  field_simp [(Real.rpow_pos_of_pos ht' _).ne']

private theorem belowQ_c4 (χ F b : ℝ) (H : ℝ→ℝ) (hH : Continuous H)
    (ha : AnalyticAt ℝ H b) : ContDiffAt ℝ 4 (belowQ χ F H) b := by
  let d : ℝ→ℝ := fun s => -χ*(9/(960*Real.pi^2*F))*H s^2
  have hd (s : ℝ) : HasDerivAt (belowQ χ F H) (d s) s := by
    have hC : Continuous (gravWeight F H) := (hH.pow 2).const_mul _
    have H' := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 s)
      hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
    have Hj := (hasDerivAt_const s (1:ℝ)).sub (H'.const_mul χ)
    change HasDerivAt (belowQ χ F H) _ s at Hj
    convert Hj using 1
    simp only [d,gravWeight,zero_sub]
    ring
  change ContDiffAt ℝ ((3:ℕ)+1) (belowQ χ F H) b
  apply contDiffAt_succ_iff_hasFDerivAt.mpr
  let L : ℝ→L[ℝ](ℝ→L[ℝ]ℝ) :=
    ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
  refine ⟨fun s => L (d s),⟨univ,univ_mem,fun s _ => (hd s).hasFDerivAt⟩,?_⟩
  have hc : ContDiffAt ℝ 3 d b :=
    (analyticAt_const.mul (ha.pow 2)).contDiffAt
  exact L.contDiff.contDiffAt.comp b hc

theorem canonicalQ_not_c4 (χ b F : ℝ) (H : ℝ→ℝ)
    (hχ : χ≠0) (hb : 0<b) (hF : 0<F) (hHb : H b≠0)
    (hH : Continuous H) (ha : AnalyticAt ℝ H b) :
    ¬ ContDiffAt ℝ 4 (canonicalQ χ b F H) b := by
  intro hq
  let f : ℝ→ℝ := fun t => canonicalQ χ b F H (b+t)-belowQ χ F H (b+t)
  have ht : ContDiffAt ℝ 4 (fun t : ℝ => b+t) 0 := by fun_prop
  have hd : ContDiffAt ℝ 4 (fun s=>canonicalQ χ b F H s-belowQ χ F H s) (b+0) := by
    simpa only [add_zero] using hq.sub (belowQ_c4 χ F b H hH ha)
  have hSmooth : ContDiffAt ℝ 4 f 0 := by
    have HH := hd.comp 0 ht
    exact HH
  have h0 : ∀ t<0, f t=0 := fun t ht =>
    sub_eq_zero.mpr (below_threshold χ b F H hb hF hH (by linarith))
  have hZero := left_zero_c4_div_seven_halves f hSmooth h0
  have hCoeff := canonicalQ_seven_halves χ b F H hb hF hH
  have he := tendsto_nhds_unique hZero hCoeff
  have hn : -(2*χ*H b^2)/(7*(1920*Real.pi^2)*F*b^((5:ℝ)/2))≠0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hχ)
      (pow_ne_zero _ hHb))) (by positivity)
  exact hn he.symm

theorem transverse_modulus_not_c4 (A : ℝ→ℂ) (g χ b F y r : ℝ) (H : ℝ→ℝ)
    (hg : 0<g) (hχ : χ≠0) (hχ₀ : 0≤χ) (hb : 0<b) (hF : 0<F)
    (hy : 0<y) (hy' : y<1) (hr : 0<r) (hS : r^2/(y*(1-y))=b)
    (hH : Continuous H) (ha : AnalyticAt ℝ H b) (hHp : ∀ s≥0, 0<H s)
    (hI : IntegrableOn (weight b F H) (Ici 0))
    (hκ : 0<kineticMargin χ b F H)
    (hMod : ∀ᶠ k in 𝓝 r,
      Complex.normSq (A k) = (releaseProfile g χ b F H (k^2/(y*(1-y))))^2) :
    ¬ ContDiffAt ℝ 4 A r := by
  intro hA
  let s : ℝ→ℝ := fun k => k^2/(y*(1-y))
  have hy₀ : 0<y*(1-y) := mul_pos hy (sub_pos.mpr hy')
  have hs₀ (k : ℝ) : 0≤s k := div_nonneg (sq_nonneg _) hy₀.le
  have hsR : s r=b := hS
  have hs : ContDiffAt ℝ 4 s r := by unfold s; fun_prop
  have HQ (k : ℝ) : 0<canonicalQ χ b F H (s k) :=
    hκ.trans_le (canonicalQ_ge_margin χ b F H hχ₀ hF hI (hs₀ k))
  have hf (k : ℝ) : 0<releaseProfile g χ b F H (s k) :=
    div_pos (mul_pos hg (hHp _ (hs₀ k))) (HQ k)
  have hre := Complex.reCLM.contDiff.contDiffAt.comp r hA
  have him := Complex.imCLM.contDiff.contDiffAt.comp r hA
  have hSq : ContDiffAt ℝ 4 (fun k => Complex.normSq (A k)) r := by
    simpa only [Complex.normSq_apply,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply]
      using (hre.mul hre).add (him.mul him)
  have hModEq : (fun k => Complex.normSq (A k)) =ᶠ[𝓝 r]
      (fun k => (releaseProfile g χ b F H (k^2/(y*(1-y))))^2) := hMod
  have hMod0 := hModEq.eq_of_nhds
  have hSq0 : Complex.normSq (A r)≠0 := by
    rw [hMod0]
    exact pow_ne_zero _ (hf r).ne'
  have hDen := hSq.sqrt hSq0
  have hnum : ContDiffAt ℝ 4 (fun k => g*H (s k)) r := by
    have h : ContDiffAt ℝ 4 H b := ha.contDiffAt
    rw [← hsR] at h
    exact contDiffAt_const.mul (h.comp r hs)
  have hDiv := hnum.div hDen ((Real.sqrt_pos.2 (lt_of_le_of_ne
    (Complex.normSq_nonneg _) hSq0.symm)).ne')
  have hRad : ContDiffAt ℝ 4 (fun k => canonicalQ χ b F H (s k)) r := by
    refine hDiv.congr_of_eventuallyEq ?_
    filter_upwards [hMod] with k hk
    change canonicalQ χ b F H (s k)=g*H (s k)/Real.sqrt (Complex.normSq (A k))
    rw [hk,Real.sqrt_sq (hf k).le,releaseProfile]
    field_simp [(HQ k).ne',hg.ne',(hHp _ (hs₀ k)).ne']
  let invS : ℝ→ℝ := fun w=>Real.sqrt (w*(y*(1-y)))
  have hEq : invS b=r := by
    change Real.sqrt (b*(y*(1-y)))=r
    rw [← hS,div_mul_cancel₀ _ hy₀.ne',Real.sqrt_sq hr.le]
  have hi : ContDiffAt ℝ 4 invS b := (contDiffAt_id.mul contDiffAt_const).sqrt (mul_pos hb hy₀).ne'
  rw [← hEq] at hRad
  have H' := hRad.comp b hi
  apply (canonicalQ_not_c4 χ b F H hχ hb hF (hHp b hb.le).ne' hH ha)
  refine H'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hb] with w hw
  change canonicalQ χ b F H w=canonicalQ χ b F H (s (invS w))
  rw [show s (invS w)=w by
    dsimp [s,invS]
    rw [Real.sq_sqrt (mul_nonneg (mem_Ioi.1 hw).le hy₀.le),mul_div_cancel_right₀ _ hy₀.ne'] ]

#print axioms left_zero_c4_littleO
#print axioms canonicalQ_not_c4
#print axioms transverse_modulus_not_c4
end
end SAQG.Release.CanonicalTransverseC4
