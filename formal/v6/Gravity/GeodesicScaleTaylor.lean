import Gravity.GeodesicHingeResidual
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SAQG.Sections.Gravity.GeodesicScaleTaylor
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section

def variationJet (f : ℝ × ℝ → ℝ) (j : ℕ) (q : ℝ × ℝ) : ℝ :=
  iteratedDeriv j (fun t => f (q.1,t)) q.2

theorem variationJet_direction (f : ℝ × ℝ → ℝ) (j : ℕ) (h : ContDiff ℝ j f)
    (q : ℝ × ℝ) :
    variationJet f j q = iteratedFDeriv ℝ j f q (fun _ => (0,1)) := by
  let a : ℝ × ℝ := (q.1,0)
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  let F : ℝ × ℝ → ℝ := fun y => f (a+y)
  have hF : ContDiff ℝ j F := h.comp (contDiff_const.add contDiff_id)
  have hh : (fun t => f (q.1,t)) = F ∘ L := by
    funext t
    simp [F, a, L]
  rw [variationJet, hh]
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hF _ le_rfl]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j (fun z => f (a+z)) (L q.2) (fun _ => L 1) = _
  rw [iteratedFDeriv_comp_add_left]
  simp [L, a]

theorem variationJet_contDiff (f : ℝ × ℝ → ℝ) (j : ℕ) (m : ℕ∞ω)
    (h : ContDiff ℝ (m+j) f) : ContDiff ℝ m (variationJet f j) := by
  have hj : (j:ℕ∞ω)≤m+j := le_add_of_nonneg_left (show 0≤m from zero_le)
  have hEq : variationJet f j = fun q => iteratedFDeriv ℝ j f q (fun _ => (0,1)) :=
    funext (variationJet_direction f j (h.of_le hj))
  rw [hEq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ
    (fun _ => (0,1))).contDiff.comp (h.iteratedFDeriv_right' (i:=j))

theorem scale_taylor_two (f : ℝ → ℝ) (a M : ℝ) (hM : 0≤M)
    (smooth : ContDiff ℝ 2 f) (bound : ∀ x ∈ uIcc (0:ℝ) a, |iteratedDeriv 2 f x|≤M) :
    |f a-f 0-a*deriv f 0|≤M*a^2/2 := by
  by_cases ha : a=0
  · simp [ha]
  have hs : ContDiffOn ℝ ((1 : WithTop ℕ∞)+1) f (uIcc 0 a) := by
    convert smooth.contDiffOn (s:=uIcc 0 a) using 1 <;> decide
  obtain ⟨s,hs',hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=1)
    (f:=f) (x:=a) (x₀:=0) (fun h => ha h.symm) hs
  have hd := iteratedDerivWithin_eq_iteratedDeriv (n:=1) (uniqueDiffOn_uIcc (fun h => ha h.symm))
    ((smooth.of_le (by norm_num : (1 : WithTop ℕ∞)≤2)).contDiffAt)
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 a)
  have hpoly : taylorWithinEval f 1 (uIcc 0 a) 0 a=f 0+a*deriv f 0 := by
    change taylorWithinEval f (0+1) (uIcc 0 a) 0 a=_
    rw [taylorWithinEval_succ,taylor_within_zero_eval,hd,iteratedDeriv_one]
    simp [smul_eq_mul]
  rw [hpoly] at hr
  norm_num at hr
  have hb := bound s (uIoo_subset_uIcc_self hs')
  rw [show f a-f 0-a*deriv f 0=f a-(f 0+a*deriv f 0) by ring,hr]
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg a)]
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (sq_nonneg a)) (by norm_num)

/-- Uniform scale Taylor estimate for the actual order-j variation slices.
Five joint derivatives control two scale derivatives of every slice j≤3. -/
theorem compact_mixed_scale_Taylor (f : ℝ × ℝ → ℝ) (h : ContDiff ℝ 5 f)
    (A T : ℝ) (hA : 0≤A) (j : ℕ) (hj : j≤3) :
    ∃ M : ℝ, 0≤M ∧ ∀ a ∈ Icc (-A) A, ∀ t ∈ Icc (-T) T,
      |variationJet f j (a,t) - variationJet f j (0,t) -
        a*deriv (fun s => variationJet f j (s,t)) 0|≤M*a^2/2 := by
  let J := variationJet f j
  have hJ : ContDiff ℝ 2 J := variationJet_contDiff f j 2
    (h.of_le (by
      have hx : 2+j≤5 := by omega
      exact_mod_cast hx))
  let Jflip : ℝ × ℝ → ℝ := fun z => J (z.2,z.1)
  have hF : ContDiff ℝ 2 Jflip := hJ.comp (contDiff_snd.prodMk contDiff_fst)
  have h₂ : Continuous (variationJet Jflip 2) :=
    (variationJet_contDiff Jflip 2 0 (by simpa using hF)).continuous
  let K := Icc (-T) T ×ˢ Icc (-A) A
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hK.bddAbove_image h₂.norm.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro a ha t ht
  apply scale_taylor_two _ _ _ (le_max_right _ _) (hJ.comp (contDiff_id.prodMk contDiff_const))
  intro s hs
  have h0 : (0:ℝ)∈Icc (-A) A := ⟨neg_nonpos.mpr hA,hA⟩
  have hx : s∈Icc (-A) A := uIcc_subset_Icc h0 ha hs
  have hb := hM (mem_image_of_mem (fun z => ‖variationJet Jflip 2 z‖) (show (t,s)∈K from ⟨ht,hx⟩))
  exact (show |variationJet Jflip 2 (t,s)| ≤ M from hb).trans (le_max_left _ _)

end
end SAQG.Sections.Gravity.GeodesicScaleTaylor

namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter MeasureTheory GeodesicBVP GeodesicParamJet
open scoped Topology Interval
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem scale_quadratic_hasDerivAt_zero (e : ℝ → ℝ) (he : e 0=0) (C : ℝ)
    (hb : ∀ᶠ a in 𝓝 0, |e a|≤C*a^2) : HasDerivAt e 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add,he,sub_zero,smul_zero]
  have hO : e =O[𝓝 (0:ℝ)] fun a => a^2 := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C,?_⟩
    exact hb.mono fun a ha => by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)] using ha
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by decide : 1 < (2:ℕ)))

def straightProfile (f : E → ℝ) (x d : E) (a : ℝ) : ℝ :=
  prim (fun t => f (x+(a*t) • d)) 1

theorem straightProfile_derivative (f : E → ℝ) (df : Differentiable ℝ f)
    (cf : Continuous (fderiv ℝ f)) (x d : E) :
    HasDerivAt (straightProfile f x d) ((fderiv ℝ f x d)/2) 0 := by
  let u : ℝ → PathFn E := fun a => pathConstL E x + a • rampL d
  let I : PathFn ℝ →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : UnitParam)).comp pathPrimL
  have hu : HasDerivAt u (rampL d) 0 := by
    simpa [u] using (((hasDerivAt_id (0:ℝ)).smul_const (rampL d)).const_add (pathConstL E x))
  have hD := (pathSuper_hasFDerivAt f df cf (u 0)).comp_hasDerivAt 0 hu
  have hI := I.hasFDerivAt.comp_hasDerivAt 0 hD
  convert hI using 1
  · funext a
    unfold straightProfile
    change prim (fun t => f (x+(a*t) • d)) 1 =
      prim (extend (pathSuper f df.continuous (u a))) 1
    apply prim_congr_unit ⟨1,zero_le_one,le_rfl⟩
    intro t
    rw [extend_apply]
    change f (x+(a*(t:ℝ)) • d) = f (x+a • ((t:ℝ) • d))
    rw [smul_smul]
  · change _ = prim (extend (pathApplyL (pathSuper (fderiv ℝ f) cf (u 0)) (rampL d))) 1
    have hJ : prim (extend (pathApplyL (pathSuper (fderiv ℝ f) cf (u 0)) (rampL d))) 1 =
        prim (fun t => (fderiv ℝ f x d)*t) 1 := by
      apply prim_congr_unit ⟨1,zero_le_one,le_rfl⟩
      intro t
      rw [extend_apply,pathApplyL_apply]
      have h0 : u 0 = pathConstL E x := by simp [u]
      rw [h0]
      change (fderiv ℝ f x) ((t:ℝ) • d) = _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hJ]
    unfold prim
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring

/-- The actual normalized path discrepancy has no scale-linear term. Its
quadratic bound is used here instead of assuming differentiability of an
energy of independent trial paths. -/
theorem UniformChart.affine_scale_derivative {Q : Type} (U : UniformChart (ℝ × Q) E)
    (q : Q) (x₀ d : E) (g₀ : E → EdgeMetric E) (M κ : ℝ) (hM : 0≤M)
    (hscale : ∀ᶠ a in 𝓝 (0:ℝ), U.scale (a,q)=a ∧ U.origin (a,q)=x₀ ∧
      U.direction (a,q)=d ∧ ∀ x, U.g ((a,q),x)=g₀ x)
    (hgeo : ∀ᶠ a in 𝓝 (0:ℝ), ∃ H : MetricTubeBounds U (a,q), H.M≤M ∧ H.κ≤κ)
    (hg : ContDiff ℝ 1 (fun x => g₀ x d d)) :
    HasDerivAt (fun a : ℝ => U.normalizedEnergy (a,q))
      ((fderiv ℝ (fun x => g₀ x d d) x₀ d)/2) 0 := by
  let f : E → ℝ := fun x => g₀ x d d
  have df : Differentiable ℝ f := hg.differentiable (by norm_num)
  have cf : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hg).2
  have hz : U.scale ((0:ℝ),q)=0 := (mem_of_mem_nhds hscale).1
  have hb0 : U.pathError ((0:ℝ),q)=0 := by
    unfold UniformChart.pathError UniformChart.straightNormalizedEnergy
    rw [U.normalizedEnergy_zero _ hz]
    unfold edgeEnergy UniformChart.scaledMetric UniformChart.place
    simp [hz]
  have hB : ∀ᶠ a in 𝓝 (0:ℝ), |U.pathError (a,q)|≤((M+4)*κ^2)*a^2 := by
    filter_upwards [hscale,hgeo] with a hA hG
    obtain ⟨H,hHM,hHκ⟩ := hG
    have hκ₂ : H.κ^2≤κ^2 := by
      have hp := H.κ_nonneg
      have hq : 0≤κ := hp.trans hHκ
      nlinarith [mul_nonneg (sub_nonneg.mpr hHκ) (add_nonneg hq hp)]
    calc
      _ ≤ (H.M+4)*|U.scale (a,q)|^2*H.κ^2 := U.pathError_bound _ H
      _ ≤ (M+4)*a^2*κ^2 := by
        rw [hA.1,sq_abs]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (add_le_add hHM le_rfl) (sq_nonneg a))
          hκ₂ (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hpath := scale_quadratic_hasDerivAt_zero (fun a => U.pathError (a,q)) hb0 _ hB
  have heq : (fun a => U.straightNormalizedEnergy (a,q)) =ᶠ[𝓝 (0:ℝ)]
      straightProfile f x₀ d := by
    filter_upwards [hscale] with a ha
    obtain ⟨hs,hx,hd,hm⟩ := ha
    unfold UniformChart.straightNormalizedEnergy edgeEnergy straightProfile prim
    apply intervalIntegral.integral_congr
    intro t _
    unfold UniformChart.scaledMetric UniformChart.place straight f
    change U.g ((a,q),U.origin (a,q) + U.scale (a,q) • (0+t • U.direction (a,q)))
        (U.direction (a,q)) (U.direction (a,q)) = g₀ (x₀+(a*t) • d) d d
    rw [hs,hx,hd,zero_add,smul_smul,hm]
  have hstraight := (straightProfile_derivative f df cf x₀ d).congr_of_eventuallyEq heq
  have h := hpath.add hstraight
  rw [zero_add] at h
  convert h using 1
  funext a
  simp only [Pi.add_apply,UniformChart.pathError]
  ring

/-- The actual normalized energy is jointly C⁵ when the supplied chart
controls and metric/connection fields are C⁵; this is a separate application
of the all-finite-order superposition/implicit derivative proof. -/
theorem UniformChart.normalizedEnergy_C5 {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] (U : UniformChart P E)
    (hs : ContDiff ℝ 5 U.scale) (ho : ContDiff ℝ 5 U.origin)
    (he : ContDiff ℝ 5 U.direction) (hΓ : ContDiff ℝ 5 U.Γ) (hg : ContDiff ℝ 5 U.g) :
    ContDiff ℝ 5 U.normalizedEnergy := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let k := 2*((U.b^2*U.L)*(U.A+U.R)^2+2*(U.b*U.K)*(U.A+U.R))
  have hk : 0≤k := by
    unfold k
    positivity [U.A_nonneg,U.R_nonneg,U.b_nonneg,U.K_nonneg,U.L_nonneg]
  have hv : ContDiffAt ℝ 5 (fun p => ((U.tube p).fixed : PathFn E)) p :=
    tube_fixed_contDiffAt U.tube p 5 (by norm_num) U.R k hk U.contract (U.fixed_inside p)
      (.of_forall fun _ => rfl) (.of_forall fun _ => le_rfl)
      (smooth_tube_update_contDiffAt U.tube U.scaledΓ 5 _ contDiffAt_const
        he.contDiffAt (U.scaledΓ_contDiff 5 hs ho hΓ) (fun _ _ => rfl))
  exact chartSignedEnergy_contDiffAt U.tube U.scaledMetric 5 p
    (U.scaledMetric_contDiff 5 hs ho hg) contDiffAt_const he.contDiffAt hv

end
end SAQG.Sections.Gravity.GeodesicRescaled
