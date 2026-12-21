import Gravity.AffineRealized
import Gravity.GeodesicScaleJetCommute

/-! §8.5 matched affine length jet. The physical origin of an individual edge
moves with the common scale, so its normalized affine start contributes the
additional constant term in its line integral. A single quadratic displacement
of all the registered vertices then matches the actual geodesic length jet. -/
namespace SAQG.Sections.Gravity.FlatDevelopedJet

open Set Filter MeasureTheory
open GeodesicBVP GeodesicParamJet GeodesicRescaled AffineStar
open scoped Topology Interval ContDiff
set_option linter.unusedSectionVars false
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def shiftedStraightProfile (f : E → ℝ) (x X d : E) (a : ℝ) : ℝ :=
  prim (fun t => f (x+a • (X+t • d))) 1

theorem shiftedStraightProfile_derivative (f : E → ℝ) (df : Differentiable ℝ f)
    (cf : Continuous (fderiv ℝ f)) (x X d : E) :
    HasDerivAt (shiftedStraightProfile f x X d)
      (fderiv ℝ f x X+(fderiv ℝ f x d)/2) 0 := by
  let v : PathFn E := pathConstL E X + rampL d
  let u : ℝ → PathFn E := fun a => pathConstL E x + a • v
  let I : PathFn ℝ →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : UnitParam)).comp pathPrimL
  have hu : HasDerivAt u v 0 := by
    simpa [u] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (pathConstL E x))
  have hD := (pathSuper_hasFDerivAt f df cf (u 0)).comp_hasDerivAt 0 hu
  have hI := I.hasFDerivAt.comp_hasDerivAt 0 hD
  convert hI using 1
  · funext a
    unfold shiftedStraightProfile
    change prim (fun t => f (x+a • (X+t • d))) 1 =
      prim (extend (pathSuper f df.continuous (u a))) 1
    apply prim_congr_unit ⟨1,zero_le_one,le_rfl⟩
    intro t
    rw [extend_apply]
    rfl
  · change _ = prim (extend (pathApplyL (pathSuper (fderiv ℝ f) cf (u 0)) v)) 1
    have hJ : prim (extend (pathApplyL (pathSuper (fderiv ℝ f) cf (u 0)) v)) 1 =
        prim (fun t => fderiv ℝ f x X+(fderiv ℝ f x d)*t) 1 := by
      apply prim_congr_unit ⟨1,zero_le_one,le_rfl⟩
      intro t
      rw [extend_apply,pathApplyL_apply]
      have h0 : u 0 = pathConstL E x := by simp [u]
      rw [h0]
      change (fderiv ℝ f x) (X+(t:ℝ) • d) = _
      rw [map_add,map_smul,smul_eq_mul,mul_comm (t:ℝ)]
    rw [hJ]
    unfold prim
    have hc : IntervalIntegrable (fun _ : ℝ => fderiv ℝ f x X) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hl : IntervalIntegrable (fun t : ℝ => (fderiv ℝ f x d)*t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc hl,intervalIntegral.integral_const_mul,integral_id]
    simp [div_eq_mul_inv]

/-- A common physical center is kept fixed. Each edge starts at x₀+aX;
the formula also permits a nonsingular smooth bounded scale agreeing with a
near zero. The constructed geodesic, rather than a straight-path surrogate,
has this derivative. -/
theorem actual_shifted_scale_derivative {Q : Type} (U : UniformChart (ℝ × Q) E)
    (q : Q) (x₀ X d : E) (g₀ : E → EdgeMetric E) (M κ : ℝ) (hM : 0≤M)
    (hscale : ∀ᶠ a in 𝓝 (0:ℝ), U.scale (a,q)=a ∧ U.origin (a,q)=x₀+a • X ∧
      U.direction (a,q)=d ∧ ∀ x, U.g ((a,q),x)=g₀ x)
    (hgeo : ∀ᶠ a in 𝓝 (0:ℝ), ∃ H : MetricTubeBounds U (a,q), H.M≤M ∧ H.κ≤κ)
    (hg : ContDiff ℝ 1 (fun x => g₀ x d d)) :
    let f := fun x => g₀ x d d
    HasDerivAt (fun a : ℝ => U.normalizedEnergy (a,q))
      (fderiv ℝ f x₀ X+(fderiv ℝ f x₀ d)/2) 0 := by
  intro f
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
      shiftedStraightProfile f x₀ X d := by
    filter_upwards [hscale] with a ha
    obtain ⟨hs,hx,hd,hm⟩ := ha
    unfold UniformChart.straightNormalizedEnergy edgeEnergy shiftedStraightProfile prim
    apply intervalIntegral.integral_congr
    intro t _
    change U.g ((a,q), U.origin (a,q)+U.scale (a,q) • (0+t • U.direction (a,q)))
        (U.direction (a,q)) (U.direction (a,q)) = g₀ (x₀+a • (X+t • d)) d d
    rw [hs,hx,hd,zero_add,hm,smul_add,add_assoc]
  have hstraight := (shiftedStraightProfile_derivative f df cf x₀ X d).congr_of_eventuallyEq heq
  have h := hpath.add hstraight
  rw [zero_add] at h
  convert h using 1
  funext a
  simp only [Pi.add_apply,UniformChart.pathError]
  ring

abbrev LinearStrain := Coord →L[ℝ] EdgeMetric Coord

def koszul (B : LinearStrain) (u v w : Coord) : ℝ :=
  ((B u) v w+(B v) u w-(B w) u v)/2

/-- Raises the Koszul covector with the verified inverse Minkowski form of the
actual affine star. The 1/2 below takes the quadratic primitive. -/
def quadMove (B : LinearStrain) (x : Coord) : Coord :=
  (1/2:ℝ) • derivedNormal (fun i => koszul B x x (axis i))

private theorem covector_dot (v : Coord →L[ℝ] ℝ) (x : Coord) :
    d4 (fun i => v (axis i)) x = v x := by
  have hx : x=(x 0) • axis 0+(x 1) • axis 1+(x 2) • axis 2+(x 3) • axis 3 := by
    funext j
    fin_cases j <;> simp [axis]
  rw [congrArg v hx]
  simp only [map_add,map_smul,smul_eq_mul]
  unfold d4
  ring

private def koszulLast (B : LinearStrain) (x : Coord) : Coord →L[ℝ] ℝ :=
  (1/2 : ℝ) • ((B x) x - (ContinuousLinearMap.apply ℝ ℝ x).comp
      ((ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) x).comp B) +
      (B x) x)

private theorem koszulLast_apply (B : LinearStrain) (x w : Coord) :
    koszulLast B x w = koszul B x x w := by
  change (1/2:ℝ)*((B x) x w-(B w) x x+(B x) x w) = _
  unfold koszul
  ring

theorem quadMove_lorentz (B : LinearStrain) (x w : Coord) :
    lorentz (quadMove B x) w = (1/2:ℝ)*koszul B x x w := by
  have h (z : Coord) : lorentz ((1/2:ℝ) • z) w = (1/2:ℝ)*lorentz z w := by
    unfold lorentz d4
    simp [Pi.smul_apply,smul_eq_mul]
    ring
  rw [quadMove,h,raised_normal]
  simp_rw [← koszulLast_apply B x]
  rw [covector_dot]

private theorem clm_add_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : Coord →L[ℝ] V) (x : Coord) : (f+g) x=f x+g x := rfl

private theorem affine_koszul_two (B : LinearStrain) (x e : Coord)
    (hsym : ∀ y u v, (B y) u v=(B y) v u) :
    koszul B (x+e) (x+e) e-koszul B x x e =
      (B x) e e + (B e) e e/2 := by
  unfold koszul
  simp only [map_add,clm_add_apply]
  rw [hsym e e x]
  ring

def moved (B : LinearStrain) (a : ℝ) (x : Coord) : Coord := x+a • quadMove B x

def movedLength (B : LinearStrain) (x y : Coord) (a : ℝ) : ℝ :=
  lorentz (moved B a y-moved B a x) (moved B a y-moved B a x)

theorem movedLength_polynomial (B : LinearStrain) (x y : Coord) (a : ℝ) :
    let e := y-x
    let v := quadMove B y-quadMove B x
    movedLength B x y a = lorentz e e + a*(2*lorentz v e)+a^2*lorentz v v := by
  dsimp only
  unfold movedLength moved lorentz d4
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Exact matched affine coefficient, for all registered edges of the star:
no metric-only substitution or independently imposed displacement. -/
theorem movedLength_derivative (B : LinearStrain) (x y : Coord)
    (hsym : ∀ n u v, (B n) u v=(B n) v u) :
    let e := y-x
    HasDerivAt (movedLength B x y) ((B x) e e+(B e) e e/2) 0 := by
  intro e
  let v := quadMove B y - quadMove B x
  have qpoly : movedLength B x y =
      fun a => lorentz e e+a*(2*lorentz v e)+a^2*lorentz v v :=
    funext (movedLength_polynomial B x y)
  have k : 2*lorentz v e = (B x) e e+(B e) e e/2 := by
    have hv : lorentz v e = lorentz (quadMove B y) e-lorentz (quadMove B x) e := by
      unfold v lorentz d4
      simp only [Pi.sub_apply]
      ring
    have hy : x+e=y := by dsimp [e]; abel
    rw [hv,quadMove_lorentz,quadMove_lorentz,←hy]
    nlinarith only [affine_koszul_two B x e hsym]
  rw [qpoly, k]
  convert (((hasDerivAt_id (0:ℝ)).mul_const ((B x) e e+(B e) e e/2)).const_add
      (lorentz e e)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (lorentz v v)) using 1
  · funext a; rfl
  · norm_num

private def metricEval (u v : Coord) : EdgeMetric Coord →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ (Coord →L[ℝ] ℝ) u)

theorem twice_eval_fderiv (g : Coord → EdgeMetric Coord) (x z u v : Coord)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y u v) x z = (fderiv ℝ g x) z u v := by
  have h := ((metricEval u v).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact congrArg (fun A : Coord →L[ℝ] ℝ => A z) h

theorem metric_fderiv_symmetric (g : Coord → EdgeMetric Coord) (x : Coord)
    (hg : DifferentiableAt ℝ g x) (hs : ∀ y, SymEdge (g y)) (z u v : Coord) :
    (fderiv ℝ g x) z u v=(fderiv ℝ g x) z v u := by
  rw [←twice_eval_fderiv g x z u v hg, ←twice_eval_fderiv g x z v u hg]
  rw [show (fun y => g y u v) = (fun y => g y v u) from funext fun y => hs y u v]

abbrev StarEdge := (Bool×Bool) × Fin 5 × Fin 5
def edgeStart (e : StarEdge) : Coord := vertex e.1 e.2.1.val
def edgeEnd (e : StarEdge) : Coord := vertex e.1 e.2.2.val
def edgeDirection (e : StarEdge) : Coord := edgeEnd e-edgeStart e

def registeredMovedLengths (B : LinearStrain) (a : ℝ) : StarEdge → ℝ :=
  fun e => movedLength B (edgeStart e) (edgeEnd e) a

def registeredActualLengths (U : UniformChart (ℝ × StarEdge) Coord) (a : ℝ) : StarEdge → ℝ :=
  fun e => U.normalizedEnergy (a,e)

def registeredAffineJet (B : LinearStrain) : StarEdge → ℝ :=
  fun e => B (edgeStart e) (edgeDirection e) (edgeDirection e) +
    B (edgeDirection e) (edgeDirection e) (edgeDirection e)/2

/-- All registered edge tests match the constant and affine coefficients of
one and the same moved global affine embedding. No independent metric choice
is made per simplex. The geodesic data use one fixed physical center x₀. -/
theorem registered_first_jet (U : UniformChart (ℝ × StarEdge) Coord) (x₀ : Coord)
    (g : Coord → EdgeMetric Coord) (M κ : ℝ) (hM : 0≤M) (hg : ContDiff ℝ 1 g)
    (sym : ∀ y, SymEdge (g y)) (form : ∀ u v, g x₀ u v=lorentz u v)
    (hscale : ∀ e : StarEdge, ∀ᶠ a in 𝓝 (0:ℝ), U.scale (a,e)=a ∧
      U.origin (a,e)=x₀+a • edgeStart e ∧ U.direction (a,e)=edgeDirection e ∧
      ∀ x, U.g ((a,e),x)=g x)
    (hgeo : ∀ e : StarEdge, ∀ᶠ a in 𝓝 (0:ℝ), ∃ H : MetricTubeBounds U (a,e), H.M≤M ∧ H.κ≤κ) :
    let B := fderiv ℝ g x₀
    registeredActualLengths U 0 = registeredMovedLengths B 0 ∧
      HasDerivAt (registeredActualLengths U) (registeredAffineJet B) 0 ∧
      HasDerivAt (registeredMovedLengths B) (registeredAffineJet B) 0 := by
  intro B
  have hd : DifferentiableAt ℝ g x₀ := hg.differentiable (by norm_num) x₀
  refine ⟨?_,hasDerivAt_pi.mpr ?_,hasDerivAt_pi.mpr ?_⟩
  · funext e
    obtain ⟨h0,hx,he,hf⟩ := mem_of_mem_nhds (hscale e)
    unfold registeredActualLengths registeredMovedLengths
    rw [U.normalizedEnergy_zero (0,e) h0,hx,he,hf]
    rw [zero_smul,add_zero,form]
    simp [movedLength,moved,edgeDirection]
  · intro e
    have heC : ContDiff ℝ 1 (fun x => g x (edgeDirection e) (edgeDirection e)) :=
      (hg.clm_apply contDiff_const).clm_apply contDiff_const
    have hh := actual_shifted_scale_derivative U e x₀ (edgeStart e) (edgeDirection e)
      g M κ hM (hscale e) (hgeo e) heC
    dsimp only at hh
    change HasDerivAt (fun a : ℝ => U.normalizedEnergy (a,e))
      ((fderiv ℝ g x₀) (edgeStart e) (edgeDirection e) (edgeDirection e) +
        (fderiv ℝ g x₀) (edgeDirection e) (edgeDirection e) (edgeDirection e)/2) 0
    simpa only [twice_eval_fderiv _ _ _ _ _ hd] using hh
  · intro e
    exact movedLength_derivative B (edgeStart e) (edgeEnd e) (metric_fderiv_symmetric g x₀ hd sym)

end
end SAQG.Sections.Gravity.FlatDevelopedJet
