import Foundation.PreparedWork

/-! Exact first variation on a differentiable measured cut at matching.
All derivatives below are right derivatives in the squared slip. -/
set_option autoImplicit false
namespace SAQG.Foundation.MeasuredCutWork
open MeasureTheory Filter Set
open scoped Topology ENNReal
open ContactAnalysis PreparedWork BoundStateWork PlanarResolvent CanonicalBoundRoot

noncomputable def overlapLinear (w t : ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  (-t) • ContinuousLinearMap.fst ℝ ℝ ℝ
  + (-(slipFactor w t)) • ContinuousLinearMap.snd ℝ ℝ ℝ

noncomputable def weightedLinear (w : ℝ) (p : ℝ×ℝ) (t : ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  weight p.1 p.2 w t • overlapLinear w t

theorem weight_fderiv (w t : ℝ) (p : ℝ×ℝ) :
    HasFDerivAt (fun q : ℝ×ℝ => weight q.1 q.2 w t) (weightedLinear w p t) p := by
  let B := overlapLinear w t
  have he (q : ℝ×ℝ) : weight q.1 q.2 w t = Real.exp (B q) * sech t := by
    unfold weight B overlapLinear
    change Real.exp (-q.1*t)*sech t*Real.exp (-(q.2*slipFactor w t)) =
      Real.exp ((-t)*q.1 + (-(slipFactor w t))*q.2)*sech t
    rw [Real.exp_add]
    have h₁ : -q.1*t = -t*q.1 := by ring
    have h₂ : -(q.2*slipFactor w t) = (-(slipFactor w t))*q.2 := by ring
    rw [h₁,h₂]
    ring
  simp_rw [he,weightedLinear,he p]
  have h := B.hasFDerivAt (x := p)
  simpa only [smul_smul,mul_comm (sech t) (Real.exp (B p))] using h.exp.mul_const (sech t)

theorem joint_overlap_diff_at_matching {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    DifferentiableAt ℝ (fun p : ℝ×ℝ => overlapIntegral p.1 p.2 w) (b,0) := by
  let c := b/2
  let q := (4*w^2)⁻¹
  let μ : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : Ioi c ×ˢ Ioo (-1:ℝ) 1 ∈ 𝓝 ((b,0):ℝ×ℝ) :=
    prod_mem_nhds (Ioi_mem_nhds (by dsimp [c]; linarith)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hs0 (t : ℝ) : 0 ≤ slipFactor w t :=
    div_nonneg (sub_nonneg.mpr (sech_le_one _)) (by positivity)
  have hsq (t : ℝ) : slipFactor w t ≤ q := by
    dsimp [slipFactor,q]
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith [sech_pos t]) (by positivity)
  have hcont : Continuous (slipFactor w) :=
    (continuous_const.sub (Real.continuous_cosh.inv₀ (fun t => (Real.cosh_pos t).ne'))).div_const _
  have hW : Continuous (weightedLinear w (b,0)) := by
    apply (weight_continuous b 0 w).smul
    exact (continuous_id.neg.smul continuous_const).add (hcont.neg.smul continuous_const)
  let C := Real.exp q
  have hI : Integrable (fun t => C * ((t+q)*Real.exp (-c*t))) μ := by
    have h := ((firstMoment_exponential_integrable hc).add
      ((exp_neg_integrableOn_Ioi 0 hc).const_mul q)).const_mul C
    convert h using 1
    funext t
    simp only [Pi.add_apply]
    ring
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p : ℝ×ℝ => weight p.1 p.2 w) (F' := fun p => weightedLinear w p)
    (s := Ioi c ×ˢ Ioo (-1:ℝ) 1) hs
    (Eventually.of_forall (fun p => (weight_continuous p.1 p.2 w).aestronglyMeasurable))
    (weight_integrable hb (le_refl _)) hW.aestronglyMeasurable
    (bound := fun t => C * ((t+q)*Real.exp (-c*t))) ?_ hI
    (Eventually.of_forall (fun t p _ => weight_fderiv w t p))
  · exact hD.differentiableAt
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    intro p hp
    have ht' : 0 < t := ht
    have hp₁ : c ≤ p.1 := (show c < p.1 from hp.1).le
    have hp₂ : -1 < p.2 := hp.2.1
    have hL : ‖overlapLinear w t‖ ≤ t+q := by
      unfold overlapLinear
      calc
        _ ≤ ‖(-t) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖(-(slipFactor w t)) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
        _ = t * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            slipFactor w t * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
          rw [norm_smul,norm_smul,norm_neg,norm_neg,Real.norm_of_nonneg ht'.le,
            Real.norm_of_nonneg (hs0 t)]
        _ ≤ t*1 + slipFactor w t*1 := add_le_add
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ..) ht'.le)
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ..) (hs0 t))
        _ ≤ _ := by simp only [mul_one]; linarith [hsq t]
    have hW₁ : Real.exp (-p.1*t) ≤ Real.exp (-c*t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp₁) ht'.le)
    have hW₂ : Real.exp (-(p.2*slipFactor w t)) ≤ C := by
      unfold C
      apply Real.exp_le_exp.mpr
      have h1 : (-p.2)*slipFactor w t ≤ 1*slipFactor w t :=
        mul_le_mul_of_nonneg_right (by linarith) (hs0 t)
      rw [one_mul] at h1
      calc _ = (-p.2)*slipFactor w t := by ring
           _ ≤ _ := h1.trans (hsq t)
    have hW₃ : weight p.1 p.2 w t ≤ Real.exp (-c*t)*C := by
      unfold weight
      have h₁ : Real.exp (-p.1*t)*sech t ≤ Real.exp (-p.1*t) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one t)
      exact mul_le_mul (h₁.trans hW₁) hW₂ (Real.exp_pos _).le (Real.exp_pos _).le
    unfold weightedLinear
    rw [norm_smul,Real.norm_of_nonneg (weight_pos ..).le]
    calc
      _ ≤ (Real.exp (-c*t)*C)*(t+q) := mul_le_mul hW₃ hL (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem joint_gapKernel_diff_at_matching {lam d w : ℝ}
    (hl : 0 < lam) (hd : 0 < d) (hw : 0 < w) :
    DifferentiableAt ℝ (fun p : ℝ×ℝ => physicalGapKernel lam p.1 p.2 w) (d,0) := by
  let b := Real.sqrt (d/lam)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hd hl)
  have hfst : DifferentiableAt ℝ (@Prod.fst ℝ ℝ) (d,0) := differentiableAt_fst
  have h₁ : DifferentiableAt ℝ (fun p : ℝ×ℝ => p.1/lam) (d,0) := by
    simpa only [div_eq_mul_inv] using hfst.mul_const lam⁻¹
  have h : DifferentiableAt ℝ (fun p : ℝ×ℝ => Real.sqrt (p.1/lam)) (d,0) :=
    (Real.hasDerivAt_sqrt (div_pos hd hl).ne').differentiableAt.comp (d,0) h₁
  change DifferentiableAt ℝ (fun p : ℝ×ℝ =>
    overlapIntegral (Real.sqrt (p.1/lam)) p.2 w / (lam*Real.sqrt (p.1/lam))) (d,0)
  have hp : DifferentiableAt ℝ (fun p : ℝ×ℝ => (Real.sqrt (p.1/lam),p.2)) (d,0) :=
    h.prodMk differentiableAt_snd
  have hnum := (joint_overlap_diff_at_matching hb hw).comp (d,0) hp
  have hden : DifferentiableAt ℝ (fun p : ℝ×ℝ => lam*Real.sqrt (p.1/lam)) (d,0) := h.const_mul lam
  have hn : (fun p : ℝ×ℝ => lam*Real.sqrt (p.1/lam)) (d,0) ≠ 0 := (mul_pos hl hb).ne'
  have hprod := hnum.mul (hden.inv hn)
  have he : (fun p : ℝ×ℝ => overlapIntegral (Real.sqrt (p.1/lam)) p.2 w /
      (lam*Real.sqrt (p.1/lam))) =
      ((fun p : ℝ×ℝ => overlapIntegral p.1 p.2 w) ∘
        (fun p : ℝ×ℝ => (Real.sqrt (p.1/lam),p.2))) *
        (fun p : ℝ×ℝ => lam*Real.sqrt (p.1/lam))⁻¹ := by
    funext p
    exact div_eq_mul_inv _ _
  rw [he]
  exact hprod

theorem joint_gapKernel_on_cut_at_matching {lam w d d' : ℝ}
    (hl : 0 < lam) (hw : 0 < w) (hd : 0 < d)
    (depth : ℝ → ℝ) (hdepth₀ : depth 0 = d)
    (hdepth : HasDerivWithinAt depth d' (Ici 0) 0) :
    HasDerivWithinAt (fun s => physicalGapKernel lam (depth s) s w)
      ((-‖boundVector hw hl hd 0 0‖^2)*d'
        - ((matchingMomentOne (Real.sqrt (d/lam)) - matchingMomentTwo (Real.sqrt (d/lam)))/
          (4*w^2))/(lam*Real.sqrt (d/lam))) (Ici 0) 0 := by
  let K := fun p : ℝ×ℝ => physicalGapKernel lam p.1 p.2 w
  let T := fderiv ℝ K (d,0)
  have hK : HasFDerivAt K T (d,0) := (joint_gapKernel_diff_at_matching hl hd hw).hasFDerivAt
  have hP₁ : HasDerivAt (fun x : ℝ => (x,(0:ℝ))) (1,0) d :=
    (hasDerivAt_id d).prodMk (hasDerivAt_const d (0 : ℝ))
  have hP₂ : HasDerivAt (fun x : ℝ => (d,x)) (0,1) 0 :=
    (hasDerivAt_const 0 d).prodMk (hasDerivAt_id 0)
  have hD₁ : HasDerivAt (fun x => physicalGapKernel lam x 0 w) (T (1,0)) d := by
    simpa only [K,Function.comp_def] using hK.comp_hasDerivAt d hP₁
  have hD₂ : HasDerivAt (fun x => physicalGapKernel lam d x w) (T (0,1)) 0 := by
    simpa only [K,Function.comp_def] using hK.comp_hasDerivAt 0 hP₂
  have he₁ : T (1,0) = -‖boundVector hw hl hd 0 0‖^2 := by
    have h := exact_gap_derivative_is_resolvent_norm hw hl hd 0 0
    rw [← hD₁.deriv]
    exact (by simpa [boundVector] using h : HasDerivAt (fun z => physicalGapKernel lam z 0 w)
      (-‖boundVector hw hl hd 0 0‖^2) d).deriv
  let b := Real.sqrt (d/lam)
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hd hl)
  have he₂ : T (0,1) = -((matchingMomentOne b-matchingMomentTwo b)/(4*w^2))/(lam*b) :=
    hD₂.deriv.symm.trans (binding_deriv_matching_moments (lam := lam) hb hw).deriv
  have hv : HasDerivWithinAt (fun s => (depth s,s)) (d',1) (Ici 0) 0 :=
    hdepth.prodMk (hasDerivWithinAt_id 0 (Ici 0))
  have h := hK.comp_hasDerivWithinAt_of_eq 0 hv (by simp [hdepth₀])
  apply h.congr_deriv
  have he : (d',1) = d' • ((1,0) : ℝ×ℝ) + (0,1) := by ext <;> simp
  rw [he,map_add,map_smul,he₁,he₂]
  change d' * (-‖boundVector hw hl hd 0 0‖^2) + _ = _
  dsimp [b]
  ring

/-- This is the exact matching-cut work identity whenever the measured
positive rooted depth admits a right derivative. No independent
variation in the microscopic coupling is inferred from the geometry. -/
theorem matching_measured_cut_variation {lam w e' j' d' : ℝ}
    (hl : 0 < lam) (hw : 0 < w) (Ec J depth : ℝ → ℝ)
    (hJ₀ : 0 < J 0) (hd₀ : 0 < depth 0)
    (hEc : HasDerivWithinAt Ec e' (Ici 0) 0)
    (hJ : HasDerivWithinAt J j' (Ici 0) 0)
    (hdepth : HasDerivWithinAt depth d' (Ici 0) 0)
    (hroot : (fun s => J s*physicalGapKernel lam (depth s) s w) =ᶠ[𝓝[Ici 0] 0] (fun _ => 1)) :
    let b := Real.sqrt (depth 0/lam)
    let ρ := preparedWeight hw hl hd₀ 0 0
    HasDerivWithinAt (fun s => Ec s+J s-depth s)
      (e'+(1-ρ)*j' + J 0*ρ/(4*w^2)*(1-matchingMomentTwo b/matchingMomentOne b)) (Ici 0) 0 ∧
    0 < J 0*ρ/(4*w^2)*(1-matchingMomentTwo b/matchingMomentOne b) := by
  let d := depth 0
  let b := Real.sqrt (d/lam)
  let ρ := preparedWeight hw hl hd₀ 0 0
  let C := (1-matchingMomentTwo b/matchingMomentOne b)/(4*w^2)
  let F := physicalGapKernel lam d 0 w
  let N := ‖boundVector hw hl hd₀ 0 0‖^2
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos hd₀ hl)
  have hN : 0 < N := sq_pos_of_pos (norm_pos_iff.mpr (boundVector_nonzero hw hl hd₀ 0 0))
  have hMom := matching_moments_ordered hb
  have hA : 0 < matchingMomentOne b := hMom.1.trans hMom.2
  have hF0 : F = matchingMomentOne b/(lam*b) := by
    unfold F physicalGapKernel bindingKernel overlapIntegral matchingMomentOne b
    simp [weight]
  have hFs : -((matchingMomentOne b-matchingMomentTwo b)/(4*w^2))/(lam*b) = -F*C := by
    unfold C
    rw [hF0]
    field_simp
  have hmem : (0:ℝ) ∈ Ici 0 := by simp
  have hbase : J 0*F = 1 := hroot.eq_of_nhdsWithin hmem
  have hFinv : F = (J 0)⁻¹ := by
    apply mul_left_cancel₀ hJ₀.ne'
    rw [mul_inv_cancel₀ hJ₀.ne']
    exact hbase
  have hρ : ρ = F^2/N := by
    simpa [ρ,F,N] using preparedWeight_formula hw hl hd₀ 0 0
  have hG := joint_gapKernel_on_cut_at_matching hl hw hd₀ depth rfl hdepth
  have hG' : HasDerivWithinAt (fun s => physicalGapKernel lam (depth s) s w)
      (-N*d'-F*C) (Ici 0) 0 := by
    convert hG using 1
    change -N*d'-F*C = -N*d' - ((matchingMomentOne b-matchingMomentTwo b)/(4*w^2))/(lam*b)
    have hs : -((matchingMomentOne b - matchingMomentTwo b)/(4*w^2)/(lam*b)) = -F*C := by
      simpa only [neg_div] using hFs
    calc
      _ = (-N*d') + (-F*C) := by ring
      _ = (-N*d') + (-((matchingMomentOne b - matchingMomentTwo b)/(4*w^2)/(lam*b))) :=
        congrArg (fun x : ℝ => (-N*d')+x) hs.symm
      _ = _ := by ring
  have hzero : HasDerivWithinAt (fun s => J s * physicalGapKernel lam (depth s) s w) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Ici (0:ℝ)) (1:ℝ)).congr_of_eventuallyEq_of_mem hroot hmem
  have hull := uniqueDiffWithinAt_Ici (0:ℝ)
  have he : j'*F+J 0*(-N*d'-F*C) = 0 :=
    ((hJ.mul hG').derivWithin hull).symm.trans (hzero.derivWithin hull)
  have hd' : d' = ρ*j' - J 0*ρ*C := by
    calc
      d' = (j'*F - J 0*F*C)/(J 0*N) := (eq_div_iff (mul_pos hJ₀ hN).ne').2 (by nlinarith only [he])
      _ = ρ*j' - J 0*ρ*C := by
        rw [hρ,hFinv]
        field_simp
  have hsign : 0 < C :=
    div_pos (sub_pos.mpr ((div_lt_one hA).2 hMom.2)) (by positivity)
  have hρpos : 0 < ρ := (preparedWeight_strict hw hl hd₀ 0 0).1
  constructor
  · have hh := (hEc.add hJ).sub hdepth
    apply hh.congr_deriv
    change e'+j'-d' = e'+(1-ρ)*j'+J 0*ρ/(4*w^2)*(1-matchingMomentTwo b/matchingMomentOne b)
    rw [hd']
    unfold C
    ring
  · change 0 < J 0*ρ/(4*w^2)*(1-matchingMomentTwo b/matchingMomentOne b)
    have hp := mul_pos (mul_pos hJ₀ hρpos) hsign
    unfold C at hp
    convert hp using 1
    ring

end SAQG.Foundation.MeasuredCutWork
