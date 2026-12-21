import Gravity.Section08CompactActualTimeJets

/-! Genuine fixed-chart scale derivative of an actual short geodesic
whose endpoints are c+a*b and c+a*(b+d). The b term is required so that
several incidence edges use one common physical hinge anchor. -/
open Filter Set MeasureTheory
open scoped Topology ContDiff Interval
namespace SAQG.Sections.Gravity.GeodesicRescaled
open GeodesicScaleTaylor GeodesicBVP GeodesicParamJet
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def movingOriginStraightProfile (f : E→ℝ) (c b d : E) (a : ℝ) :=
  prim (fun s=>f (c+a • (b+s • d))) 1

theorem actual_movingOriginStraightProfile_derivative
    (f : E→ℝ) (df : Differentiable ℝ f) (cf : Continuous (fderiv ℝ f))
    (c b d : E) :
    HasDerivAt (movingOriginStraightProfile f c b d)
      (fderiv ℝ f c (b+(1/2:ℝ) • d)) 0 := by
  let e : PathFn E := pathConstL E b+rampL d
  let u : ℝ→PathFn E := fun a=>pathConstL E c+a • e
  let I : PathFn ℝ→L[ℝ]ℝ :=
    (ContinuousMap.evalCLM ℝ (⟨1,zero_le_one,le_rfl⟩ : UnitParam)).comp pathPrimL
  have hu : HasDerivAt u e 0 := by
    simpa [u] using (((hasDerivAt_id (0:ℝ)).smul_const e).const_add (pathConstL E c))
  have hD := (pathSuper_hasFDerivAt f df cf (u 0)).comp_hasDerivAt 0 hu
  have hI := I.hasFDerivAt.comp_hasDerivAt 0 hD
  convert hI using 1
  · funext a
    unfold movingOriginStraightProfile
    change prim (fun t=>f (c+a • (b+t • d))) 1=
      prim (extend (pathSuper f df.continuous (u a))) 1
    apply prim_congr_unit ⟨1,zero_le_one,le_rfl⟩
    intro t
    rw [extend_apply]
    rfl
  · change _ = prim (extend (pathApplyL (pathSuper (fderiv ℝ f) cf (u 0)) e)) 1
    have J : prim (extend (pathApplyL (pathSuper (fderiv ℝ f) cf (u 0)) e)) 1=
        prim (fun t=>fderiv ℝ f c b+fderiv ℝ f c d*t) 1 := by
      apply prim_congr_unit ⟨1,zero_le_one,le_rfl⟩
      intro t
      rw [extend_apply,pathApplyL_apply]
      have h0 : u 0=pathConstL E c := by simp [u]
      rw [h0]
      change fderiv ℝ f c (b+(t:ℝ) • d)=_
      rw [map_add,map_smul,smul_eq_mul,mul_comm]
    rw [J,map_add,map_smul,smul_eq_mul]
    unfold prim
    have H : IntervalIntegrable (fun t : ℝ=>fderiv ℝ f c d*t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (intervalIntegrable_const) H,
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id]
    norm_num
    ring

theorem UniformChart.actual_moving_origin_scale_derivative {Q : Type}
    (U : UniformChart (ℝ×Q) E) (q : Q) (c b d : E) (g : E→EdgeMetric E)
    (M κ : ℝ) (hM : 0≤M)
    (hscale : ∀ᶠ a in 𝓝 (0:ℝ), U.scale (a,q)=a ∧ U.origin (a,q)=c+a • b ∧
      U.direction (a,q)=d ∧ ∀ x,U.g ((a,q),x)=g x)
    (hgeo : ∀ᶠ a in 𝓝 (0:ℝ), ∃ H : MetricTubeBounds U (a,q), H.M≤M ∧ H.κ≤κ)
    (hg : ContDiff ℝ 1 (fun x=>g x d d)) :
    HasDerivAt (fun a : ℝ=>U.normalizedEnergy (a,q))
      (fderiv ℝ (fun x=>g x d d) c (b+(1/2:ℝ) • d)) 0 := by
  let f : E→ℝ := fun x=>g x d d
  have df : Differentiable ℝ f := hg.differentiable (by norm_num)
  have cf : Continuous (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hg).2
  have hz : U.scale ((0:ℝ),q)=0 := (mem_of_mem_nhds hscale).1
  have hb0 : U.pathError ((0:ℝ),q)=0 := by
    unfold UniformChart.pathError UniformChart.straightNormalizedEnergy
    rw [U.normalizedEnergy_zero _ hz]
    unfold edgeEnergy UniformChart.scaledMetric UniformChart.place
    simp [hz]
  have HB : ∀ᶠ a in 𝓝 (0:ℝ),|U.pathError (a,q)|≤((M+4)*κ^2)*a^2 := by
    filter_upwards [hscale,hgeo] with a hA hG
    obtain ⟨H,hHM,hHκ⟩ := hG
    have hκ₂ : H.κ^2≤κ^2 :=
      pow_le_pow_left₀ H.κ_nonneg hHκ _
    calc
      _ ≤ (H.M+4)*|U.scale (a,q)|^2*H.κ^2 := U.pathError_bound _ H
      _ ≤ (M+4)*a^2*κ^2 := by
        rw [hA.1,sq_abs]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (add_le_add hHM le_rfl) (sq_nonneg a))
          hκ₂ (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hpath := scale_quadratic_hasDerivAt_zero (fun a=>U.pathError (a,q)) hb0 _ HB
  have E : (fun a=>U.straightNormalizedEnergy (a,q))=ᶠ[𝓝 (0:ℝ)]
      movingOriginStraightProfile f c b d := by
    filter_upwards [hscale] with a ha
    obtain ⟨hs,hx,hd,hm⟩ := ha
    unfold UniformChart.straightNormalizedEnergy edgeEnergy movingOriginStraightProfile prim
    apply intervalIntegral.integral_congr
    intro t _
    unfold UniformChart.scaledMetric UniformChart.place straight f
    change U.g ((a,q),U.origin (a,q)+U.scale (a,q) • (0+t • U.direction (a,q)))
      (U.direction (a,q)) (U.direction (a,q))=g (c+a • (b+t • d)) d d
    rw [hs,hx,hd,zero_add,hm,smul_add,add_assoc]
  have H := hpath.add ((actual_movingOriginStraightProfile_derivative f df cf c b d).congr_of_eventuallyEq E)
  rw [zero_add] at H
  convert H using 1
  funext a
  simp only [Pi.add_apply,UniformChart.pathError]
  ring

#print axioms actual_movingOriginStraightProfile_derivative
#print axioms UniformChart.actual_moving_origin_scale_derivative
end
end SAQG.Sections.Gravity.GeodesicRescaled
