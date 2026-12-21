import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! §9 quiet reference: actual meridian profiles, an analytic unit-speed width
arc of positive width and the registered pullback to the quiet product metric.
The compact block's coordinate line element is specified as in the manuscript;
this does not construct the subsequent time-dependent analytic immersion. -/

namespace SAQG.Sections.Gravity.QuietMaterialReference
open IntervalIntegrable Set Filter MeasureTheory
noncomputable section

def S (S0 x : ℝ) : ℝ := S0-x^2/(4*S0)
def S₁ (S0 x : ℝ) : ℝ := -(2*x)/(4*S0)
def B (S0 d x : ℝ) : ℝ := Real.sqrt (S S0 x^2-d^2)
def B₁ (S0 d x : ℝ) : ℝ := S S0 x*S₁ S0 x/B S0 d x
def f (S0 d x : ℝ) : ℝ := ((B S0 d x)^2-(B S0 d 0)^2)/(2*d)
def f₁ (S0 d x : ℝ) : ℝ := B S0 d x*B₁ S0 d x/d
def Z₁ (S0 d x : ℝ) : ℝ := Real.sqrt (1-(B₁ S0 d x)^2-(f₁ S0 d x)^2)
def Z (S0 d x : ℝ) : ℝ := ∫ u in 0..x, Z₁ S0 d u

theorem S_hasDeriv (S0 x : ℝ) : HasDerivAt (S S0) (S₁ S0 x) x := by
  have H := (hasDerivAt_const x S0).sub (((hasDerivAt_id x).pow 2).div_const (4*S0))
  convert H using 1 <;> first | rfl | simp [S₁, neg_div]

private theorem S_cont (S0 : ℝ) : Continuous (S S0) := by unfold S; fun_prop
private theorem S₁_cont (S0 : ℝ) : Continuous (S₁ S0) := by unfold S₁; fun_prop
private theorem B_cont (S0 d : ℝ) : Continuous (B S0 d) := by
  unfold B
  exact Real.continuous_sqrt.comp (((S_cont S0).pow 2).sub continuous_const)

theorem B_hasDeriv (S0 d x : ℝ) (h : 0 < S S0 x^2-d^2) :
    HasDerivAt (B S0 d) (B₁ S0 d x) x := by
  have H := (((S_hasDeriv S0 x).pow 2).sub (hasDerivAt_const x (d^2))).sqrt h.ne'
  convert H using 1 <;> first | rfl | (simp only [B₁, B, Pi.pow_apply, Pi.sub_apply]; ring)

theorem f_hasDeriv (S0 d x : ℝ) (h : 0 < S S0 x^2-d^2) (hd : d ≠ 0) :
    HasDerivAt (f S0 d) (f₁ S0 d x) x := by
  have H := (((B_hasDeriv S0 d x h).pow 2).sub
    (hasDerivAt_const x ((B S0 d 0)^2))).div_const (2*d)
  convert H using 1 <;> first | rfl | (unfold f₁; field_simp; ring)

/-- Work inside a common small meridian tube; positivity here is strict
and natural at x=0, not a global assumption about continuation of the profile. -/
theorem Z_hasDeriv (S0 d R x : ℝ) (hx : x ∈ Ioo (-R) R) (hR : 0 < R)
    (hB : ∀ u ∈ Ioo (-R) R, 0 < S S0 u^2-d^2) :
    HasDerivAt (Z S0 d) (Z₁ S0 d x) x := by
  have hB₁ : ContinuousOn (B₁ S0 d) (Ioo (-R) R) :=
    (((S_cont S0).mul (S₁_cont S0)).continuousOn).div (B_cont S0 d).continuousOn
      (fun u hu => (Real.sqrt_pos.2 (hB u hu)).ne')
  have hf₁ : ContinuousOn (f₁ S0 d) (Ioo (-R) R) :=
    ((B_cont S0 d).continuousOn.mul hB₁).div_const _
  have hz : ContinuousOn (Z₁ S0 d) (Ioo (-R) R) :=
    Real.continuous_sqrt.comp_continuousOn ((continuousOn_const.sub (hB₁.pow 2)).sub (hf₁.pow 2))
  have hsub : Set.uIcc (0:ℝ) x ⊆ Ioo (-R) R :=
    (Set.ordConnected_Ioo (a := -R) (b := R)).uIcc_subset ⟨by linarith,hR⟩ hx
  have hi : IntervalIntegrable (Z₁ S0 d) MeasureTheory.volume 0 x :=
    (hz.mono hsub).intervalIntegrable
  have hcont : ContinuousAt (Z₁ S0 d) x :=
    hz.continuousAt (isOpen_Ioo.mem_nhds hx)
  exact intervalIntegral.integral_hasDerivAt_right hi (hz.stronglyMeasurableAtFilter isOpen_Ioo x hx) hcont

theorem meridian_tube_exists (S0 d : ℝ) (h : 0 < S0^2-d^2) :
    ∃ R > 0, ∀ x ∈ Ioo (-R) R,
      0 < S S0 x^2-d^2 ∧ 0 < 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2 := by
  have h₀ : 0 < S S0 0^2-d^2 := by simpa [S] using h
  have hb : ContinuousAt (B₁ S0 d) 0 :=
    (((S_cont S0).mul (S₁_cont S0)).continuousAt).div (B_cont S0 d).continuousAt
      (Real.sqrt_pos.2 h₀).ne'
  have hf : ContinuousAt (f₁ S0 d) 0 :=
    ((B_cont S0 d).continuousAt.mul hb).div_const _
  have hpC : ContinuousAt (fun x => S S0 x^2-d^2) 0 :=
    (((S_cont S0).pow 2).sub continuous_const).continuousAt
  have hp : ∀ᶠ x in nhds (0:ℝ), 0 < S S0 x^2-d^2 :=
    hpC.eventually (isOpen_Ioi.mem_nhds h₀)
  have hz₀ : 0 < 1-(B₁ S0 d 0)^2-(f₁ S0 d 0)^2 := by norm_num [B₁,S₁,f₁]
  have hzC : ContinuousAt (fun x => 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2) 0 :=
    (continuousAt_const.sub (hb.pow 2)).sub (hf.pow 2)
  have hz : ∀ᶠ x in nhds (0:ℝ), 0 < 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2 :=
    hzC.eventually (isOpen_Ioi.mem_nhds hz₀)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.1 (hp.and hz)
  refine ⟨R,hR,fun x hx => hsub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact hx

structure Tangent where
  t : ℝ
  z : ℝ
  x : ℝ
  y : ℝ

def quietComponents (a b η d B bp fp zp y : ℝ) (v : Tangent) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let fs := (fp+zp)*v.x/Real.sqrt 2
  let zc := (zp-fp)*v.x/Real.sqrt 2
  let L0 := b*v.z-a*fs
  let T := Real.cosh η*v.t+Real.sinh η*L0
  let ell := Real.sinh η*v.t+Real.cosh η*L0
  let X1 := bp*Real.cos y*v.x-B*Real.sin y*v.y
  let X2 := bp*Real.sin y*v.x+B*Real.cos y*v.y
  let az := a*v.z+b*fs
  (T,ell,X1,X2,zc,az,d*v.y)

/-- The unit-speed positive-width arc is supplied explicitly, not encoded as a
constraint on the pullback. -/
def LArc (ell : ℝ) : ℝ := Real.cos ell
def wArc (ell : ℝ) : ℝ := 2+Real.sin ell

theorem real_width_arc (ell : ℝ) :
    0 < wArc ell ∧ HasDerivAt LArc (-Real.sin ell) ell ∧
    HasDerivAt wArc (Real.cos ell) ell ∧
    (-Real.sin ell)^2+(Real.cos ell)^2=1 := by
  refine ⟨?_,Real.hasDerivAt_cos ell,?_,?_⟩
  · unfold wArc; linarith [Real.neg_one_le_sin ell]
  · change HasDerivAt (fun θ : ℝ => 2+Real.sin θ) (Real.cos ell) ell
    exact (Real.hasDerivAt_sin ell).const_add 2
  · simp

theorem actual_quiet_norm (S0 d a b η x y ell : ℝ) (v : Tangent)
    (hab : a^2+b^2=1) (hB : 0 < S S0 x^2-d^2)
    (hx : 0 ≤ 1-(B₁ S0 d x)^2-(f₁ S0 d x)^2) :
    let u := quietComponents a b η d (B S0 d x) (B₁ S0 d x)
      (f₁ S0 d x) (Z₁ S0 d x) y v;
    (-u.1^2+(-Real.sin ell*u.2.1)^2+(Real.cos ell*u.2.1)^2+
      u.2.2.1^2+u.2.2.2.1^2+u.2.2.2.2.1^2+u.2.2.2.2.2.1^2+u.2.2.2.2.2.2^2)
      = -v.t^2+v.z^2+v.x^2+(S S0 x)^2*v.y^2 := by
  dsimp only [quietComponents]
  let s := Real.sqrt 2
  let B0 := B S0 d x
  let bp := B₁ S0 d x
  let fp := f₁ S0 d x
  let zp := Z₁ S0 d x
  have hs : s ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hss : s^2=2 := Real.sq_sqrt (by norm_num)
  have hR : B0^2 = (S S0 x)^2-d^2 := Real.sq_sqrt hB.le
  have hp : zp^2 = 1-bp^2-fp^2 := Real.sq_sqrt hx
  let fs := (fp+zp)*v.x/s
  let zc := (zp-fp)*v.x/s
  let L0 := b*v.z-a*fs
  let T := Real.cosh η*v.t+Real.sinh η*L0
  let l := Real.sinh η*v.t+Real.cosh η*L0
  have hArc : (-Real.sin ell*l)^2+(Real.cos ell*l)^2=l^2 := by
    linear_combination (l^2)*Real.sin_sq_add_cos_sq ell
  have hBoost : -T^2+l^2 = -v.t^2+L0^2 := by
    dsimp [T,l]
    linear_combination (L0^2-v.t^2)*Real.cosh_sq_sub_sinh_sq η
  have hMix : L0^2+(a*v.z+b*fs)^2 = v.z^2+fs^2 := by
    dsimp [L0]
    linear_combination (v.z^2+fs^2)*hab
  have hCircle : (bp*Real.cos y*v.x-B0*Real.sin y*v.y)^2+
      (bp*Real.sin y*v.x+B0*Real.cos y*v.y)^2 = bp^2*v.x^2+B0^2*v.y^2 := by
    linear_combination (bp^2*v.x^2+B0^2*v.y^2)*Real.sin_sq_add_cos_sq y
  have hHalf : fs^2+zc^2=(fp^2+zp^2)*v.x^2 := by
    dsimp [fs,zc]
    field_simp [hs]
    linear_combination -(fp^2+zp^2)*v.x^2*hss
  change -T^2+(-Real.sin ell*l)^2+(Real.cos ell*l)^2+
    (bp*Real.cos y*v.x-B0*Real.sin y*v.y)^2+
    (bp*Real.sin y*v.x+B0*Real.cos y*v.y)^2+zc^2+(a*v.z+b*fs)^2+(d*v.y)^2 = _
  linear_combination hArc+hBoost+hMix+hCircle+hHalf+v.y^2*hR+v.x^2*hp

#print axioms actual_quiet_norm
#print axioms meridian_tube_exists
#print axioms Z_hasDeriv

end
end SAQG.Sections.Gravity.QuietMaterialReference
