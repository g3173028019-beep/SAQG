import Gravity.GeodesicBVP
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Ring.Units

/-! Parametric fixed points and their application to the chart BVP. The general
tube theorem distinguishes the Banach implicit-function step from establishing
smoothness of the actual force as a map into a uniform path space. -/
namespace SAQG.Sections.Gravity.GeodesicParamJet

open Set Filter ContinuousLinearMap GeodesicBVP
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
noncomputable section

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The Neumann inverse is an actual Banach space isomorphism. -/
theorem identity_sub_invertible (A : X →L[ℝ] X) (hA : ‖A‖ < 1) :
    ((ContinuousLinearMap.id ℝ X)-A).IsInvertible := by
  let u := Units.oneSub A hA
  refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ X u, ?_⟩
  ext x
  change (ContinuousLinearEquiv.unitsEquiv ℝ X u) x = _
  rw [ContinuousLinearEquiv.unitsEquiv_apply]
  rfl

/-- Local differentiability of the selected fixed point, using the actual Banach
IFT and a uniform contraction on a common ball. It is not necessary to assume
continuity or differentiability of the branch `v` before invoking the theorem. -/
theorem parametric_fixed_contDiffAt (T : P × X → X) (v : P → X) (p₀ : P)
    (n : ℕ∞ω) (hn : n ≠ 0) (r k : ℝ) (hk₀ : 0 ≤ k) (hk : k < 1)
    (hinside : ‖v p₀‖ < r)
    (hfix : ∀ᶠ p in 𝓝 p₀, T (p, v p) = v p)
    (hball : ∀ᶠ p in 𝓝 p₀, ‖v p‖ ≤ r)
    (hcontract : ∀ᶠ p in 𝓝 p₀, ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖T (p,x)-T (p,y)‖ ≤ k*‖x-y‖)
    (hsmooth : ContDiffAt ℝ n T (p₀, v p₀)) :
    ContDiffAt ℝ n v p₀ := by
  let u := (p₀, v p₀)
  let R : P × X → X := fun a => a.2 - T a
  have hc : ContDiffAt ℝ n R u := contDiffAt_snd.sub hsmooth
  have hd : DifferentiableAt ℝ T u := hsmooth.differentiableAt hn
  let A := (fderiv ℝ T u).comp (.inr ℝ P X)
  have hs : fderiv ℝ (fun w : X => T (p₀,w)) (v p₀) = A :=
    (hd.hasFDerivAt.comp (v p₀) (hasFDerivAt_prodMk_right p₀ (v p₀))).fderiv
  have hA : ‖A‖ ≤ k := by
    rw [← hs]
    apply norm_fderiv_le_of_lip' ℝ hk₀
    have hb : ∀ᶠ w : X in 𝓝 (v p₀), ‖w‖ < r :=
      isOpen_lt continuous_norm continuous_const |>.mem_nhds hinside
    filter_upwards [hb] with w hw
    exact (mem_of_mem_nhds hcontract) w (v p₀) hw.le hinside.le
  have hf : (fderiv ℝ R u).comp (.inr ℝ P X) = (.id ℝ X)-A := by
    dsimp only [R]
    rw [fderiv_fun_sub differentiableAt_snd hd, fderiv_snd, sub_comp, snd_comp_inr]
  have hi : ((fderiv ℝ R u).comp (.inr ℝ P X)).IsInvertible := by
    rw [hf]
    exact identity_sub_invertible A (hA.trans_lt hk)
  let ψ := hc.implicitFunction hn hi
  have hψ : ContDiffAt ℝ n ψ p₀ := hc.contDiffAt_implicitFunction hn hi
  have hψ₀ : ψ p₀ = v p₀ := hc.implicitFunction_apply_self hn hi
  have hR : R u = 0 := by
    change v p₀ - T (p₀, v p₀) = 0
    rw [mem_of_mem_nhds hfix, sub_self]
  have hsol : ∀ᶠ p in 𝓝 p₀, T (p, ψ p) = ψ p := by
    filter_upwards [hc.eventually_apply_implicitFunction hn hi] with p hp
    exact (sub_eq_zero.mp (hp.trans hR)).symm
  have hψBall : ∀ᶠ p in 𝓝 p₀, ‖ψ p‖ < r := by
    apply hψ.continuousAt.norm.eventually_lt continuousAt_const
    rwa [hψ₀]
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hfix,hball,hcontract,hsol,hψBall] with p hp hv hf hψp hψb
  have he := hf (v p) (ψ p) hv hψb.le
  rw [hp,hψp] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (v p-ψ p)]) (norm_nonneg _)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem tube_update_sub_bound (D : EdgeTube E) (v w : PathFn E)
    (hv : ‖v‖ ≤ D.r) (hw : ‖w‖ ≤ D.r) :
    ‖greenMap (D.force v) - greenMap (D.force w)‖ ≤ (2*D.forceLip)*‖v-w‖ := by
  rw [←greenMap_sub]
  calc
    _ ≤ 2*‖D.force v-D.force w‖ := greenMap_bound _
    _ ≤ 2*(D.forceLip*‖v-w‖) :=
      mul_le_mul_of_nonneg_left (D.force_sub_bound v w hv hw) (by norm_num)
    _ = _ := by ring

/-- Application to the existing, non-postulated geodesic fixed points. Smoothness
of the actual uniform-norm Green/Christoffel update is a separate hypothesis
in this general theorem; the contraction and branch conditions are derived. -/
theorem tube_fixed_contDiffAt (D : P → EdgeTube E) (p₀ : P) (n : ℕ∞ω)
    (hn : n ≠ 0) (r k : ℝ) (hk₀ : 0 ≤ k) (hk : k < 1)
    (hinside : ‖((D p₀).fixed : PathFn E)‖ < r)
    (hr : ∀ᶠ p in 𝓝 p₀, (D p).r = r)
    (hK : ∀ᶠ p in 𝓝 p₀, 2*(D p).forceLip ≤ k)
    (hsmooth : ContDiffAt ℝ n (fun a : P × PathFn E => greenMap ((D a.1).force a.2))
      (p₀, ((D p₀).fixed : PathFn E))) :
    ContDiffAt ℝ n (fun p => ((D p).fixed : PathFn E)) p₀ := by
  apply parametric_fixed_contDiffAt
    (fun a : P × PathFn E => greenMap ((D a.1).force a.2))
    (fun p => ((D p).fixed : PathFn E)) p₀ n hn r k hk₀ hk hinside
  · exact Filter.Eventually.of_forall fun p => (D p).fixed_eq
  · filter_upwards [hr] with p hp
    rw [← hp]
    exact ((D p).ball_iff _).mp (D p).fixed.property
  · filter_upwards [hr,hK] with p hp hKp
    intro v w hv hw
    rw [← hp] at hv hw
    exact (tube_update_sub_bound (D p) v w hv hw).trans
      (mul_le_mul_of_nonneg_right hKp (norm_nonneg _))
  · exact hsmooth

end
end SAQG.Sections.Gravity.GeodesicParamJet

namespace SAQG.Sections.Gravity.GeodesicParamJet
open Set Filter ContinuousLinearMap GeodesicBVP MeasureTheory
open scoped Topology ContDiff Interval
set_option linter.unusedSectionVars false
noncomputable section
variable {E F P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]

def pathConstL (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] PathFn F :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const UnitParam
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le_of_nonempty _).mpr (fun _ => le_rfl))

def rampL : E →L[ℝ] PathFn E :=
  LinearMap.mkContinuous
    { toFun := fun e => ⟨fun t => (t:ℝ) • e, continuous_subtypeVal.smul continuous_const⟩
      map_add' := fun x y => ContinuousMap.ext fun t => smul_add (t:ℝ) x y
      map_smul' := fun c x => ContinuousMap.ext fun t => smul_comm (t:ℝ) c x }
    1 (fun x => by
      rw [one_mul]
      apply (ContinuousMap.norm_le_of_nonempty _).mpr
      intro t
      change ‖(t:ℝ) • x‖ ≤ ‖x‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) t.property.2)

variable [CompleteSpace E]

def pathPrim (f : PathFn E) : PathFn E :=
  ⟨fun t => prim (extend f) t, (prim_cont (extend_cont f)).comp continuous_subtypeVal⟩

theorem pathPrim_sub (f g : PathFn E) : pathPrim (f-g) = pathPrim f-pathPrim g := by
  apply ContinuousMap.ext
  intro t
  exact prim_sub (extend_cont f) (extend_cont g) t

theorem pathPrim_smul (c : ℝ) (f : PathFn E) : pathPrim (c • f) = c • pathPrim f := by
  apply ContinuousMap.ext
  intro t
  exact intervalIntegral.integral_smul c (extend f)

def pathPrimL : PathFn E →L[ℝ] PathFn E :=
  LinearMap.mkContinuous
    { toFun := pathPrim
      map_add' := fun f g => by
        have h := pathPrim_sub (f+g) g
        rw [add_sub_cancel_right] at h
        exact eq_add_of_sub_eq h.symm
      map_smul' := pathPrim_smul }
    1 (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le_of_nonempty _).mpr (displacement_bound f))

def greenL : PathFn E →L[ℝ] PathFn E :=
  pathPrimL - (pathConstL E).comp
    ((ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : UnitParam)).comp
      (pathPrimL.comp pathPrimL))

@[simp] theorem greenL_apply (f : PathFn E) : greenL f = greenMap f := by
  ext t
  change prim (extend f) t - prim (extend (pathPrim f)) 1 = greenVel f t
  unfold greenVel GeodesicBVP.center
  congr 1
  unfold prim
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
  have h := extend_apply (pathPrim f) (⟨s,hs⟩ : UnitParam)
  exact h

def pathApply (z : PathFn (E →L[ℝ] F) × PathFn E) : PathFn F :=
  ⟨fun t => z.1 t (z.2 t), z.1.continuous.clm_apply z.2.continuous⟩

/-- Pointwise bounded-operator evaluation is bounded bilinear in the sup-norm
path topology, not just separately smooth at each time. -/
theorem pathApply_bilinear : IsBoundedBilinearMap ℝ (pathApply (E:=E) (F:=F)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨1, by norm_num, ?_⟩⟩
  · intro f g v
    apply ContinuousMap.ext
    intro t
    rfl
  · intro c f v
    apply ContinuousMap.ext
    intro t
    rfl
  · intro f v w
    apply ContinuousMap.ext
    intro t
    exact map_add (f t) (v t) (w t)
  · intro c f v
    apply ContinuousMap.ext
    intro t
    exact map_smul (f t) c (v t)
  · intro f v
    rw [one_mul]
    apply (ContinuousMap.norm_le_of_nonempty _).mpr
    intro t
    exact ((f t).le_opNorm (v t)).trans
      (mul_le_mul (f.norm_coe_le_norm _) (v.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

def positionPath (D : EdgeTube E) (v : PathFn E) : PathFn E :=
  pathConstL E D.start + rampL D.e + pathPrimL v

def velocityPath (D : EdgeTube E) (v : PathFn E) : PathFn E :=
  pathConstL E D.e + v

theorem positionPath_apply (D : EdgeTube E) (v : PathFn E) (t : UnitParam) :
    positionPath D v t = D.pos v t := rfl

theorem velocityPath_apply (D : EdgeTube E) (v : PathFn E) (t : UnitParam) :
    velocityPath D v t = D.vel v t := by
  change D.e+v t = D.e+extend v t
  rw [extend_apply]

end
end SAQG.Sections.Gravity.GeodesicParamJet
