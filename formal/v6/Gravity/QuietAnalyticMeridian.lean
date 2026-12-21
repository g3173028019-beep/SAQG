import Gravity.QuietMaterialReference
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Meridional analytic primitive for the literal §9 field. A local
complex primitive is constructed and identified with the existing real
interval integral by equality of derivatives and its base value. -/
open Set Filter Metric
open scoped Topology
namespace SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference
noncomputable section
set_option maxHeartbeats 550000

section Primitive

/-- Restrict a genuine holomorphic primitive to the real interval and
identify the prescribed real primitive by its derivative and base value. -/
theorem real_analytic_primitive_of_holomorphic_jet
    (g g₁ : ℝ→ℝ) (F : ℂ→ℂ) (x : ℝ)
    (hf : AnalyticAt ℂ F (x:ℂ))
    (hr : ∀ᶠ u : ℝ in 𝓝 x, (F (u:ℂ)).re=g₁ u)
    (hg : ∀ᶠ u : ℝ in 𝓝 x, HasDerivAt g (g₁ u) u) :
    AnalyticAt ℝ g x := by
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.eventually_nhds_iff.mp (hr.and hg)
  have hf' := Complex.analyticAt_iff_eventually_differentiableAt.mp hf
  obtain ⟨r₂,hr₂,h₂⟩ := Metric.eventually_nhds_iff.mp hf'
  have hd : DifferentiableOn ℂ F (ball (x:ℂ) r₂) :=
    fun z hz => (h₂ (by exact hz)).differentiableWithinAt
  obtain ⟨G,hG0,hG⟩ := hd.isExactOn_ball.with_val_at (x:ℂ) (g x:ℂ)
  have hGana : AnalyticAt ℂ G (x:ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Metric.ball_mem_nhds (x:ℂ) hr₂] with z hz
    exact (hG z hz).differentiableAt
  let r := min r₁ r₂
  have hr0 : 0<r := lt_min hr₁ hr₂
  have hOnG : ∀ u ∈ ball x r, HasDerivAt (fun w : ℝ => (G (w:ℂ)).re) (g₁ u) u := by
    intro u hu
    have hu₁ : u ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hu
    have hu₂ : (u:ℂ) ∈ ball (x:ℂ) r₂ := by
      rw [mem_ball,Complex.isometry_ofReal.dist_eq]
      exact lt_of_lt_of_le (mem_ball.mp hu) (min_le_right _ _)
    have hs := (hG _ hu₂).real_of_complex
    rw [(h₁ (mem_ball.mp hu₁)).1] at hs
    exact hs
  have hOng : ∀ u ∈ ball x r, HasDerivAt g (g₁ u) u :=
    fun u hu => (h₁ (mem_ball.mp (ball_subset_ball (min_le_left _ _) hu))).2
  have he : (ball x r).EqOn g (fun w : ℝ => (G (w:ℂ)).re) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball x r).isPreconnected
      (fun u hu => (hOng u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hOnG u hu).differentiableAt.differentiableWithinAt) ?_
      (mem_ball_self hr0) ?_
    · intro u hu
      rw [(hOng u hu).deriv,(hOnG u hu).deriv]
    · rw [hG0,Complex.ofReal_re]
  apply hGana.re_ofReal.congr
  filter_upwards [Metric.ball_mem_nhds x hr0] with u hu
  exact (he hu).symm

end Primitive

section Meridian

private def principalRoot (z : ℂ) : ℂ := Complex.exp (Complex.log z*(1/2))
private def CS (S0 : ℝ) (z : ℂ) : ℂ := (S0:ℂ)-z^2/(4*(S0:ℂ))
private def CS₁ (S0 : ℝ) (z : ℂ) : ℂ := -(2*z)/(4*(S0:ℂ))
private def CRad (S0 d : ℝ) (z : ℂ) : ℂ := CS S0 z^2-(d:ℂ)^2
private def CB (S0 d : ℝ) (z : ℂ) : ℂ := principalRoot (CRad S0 d z)
private def CB₁ (S0 d : ℝ) (z : ℂ) : ℂ := CS S0 z*CS₁ S0 z/CB S0 d z
private def CF₁ (S0 d : ℝ) (z : ℂ) : ℂ := CB S0 d z*CB₁ S0 d z/(d:ℂ)
private def CZrad (S0 d : ℝ) (z : ℂ) : ℂ := 1-(CB₁ S0 d z)^2-(CF₁ S0 d z)^2
private def CZ₁ (S0 d : ℝ) (z : ℂ) : ℂ := principalRoot (CZrad S0 d z)

private theorem principalRoot_real (x : ℝ) (hx : 0<x) :
    principalRoot (x:ℂ)=(Real.sqrt x:ℂ) := by
  rw [principalRoot,← Complex.ofReal_log hx.le,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
  push_cast
  rfl

private theorem principalRoot_analytic (z : ℂ) (hz : z∈Complex.slitPlane) :
    AnalyticAt ℂ principalRoot z := by
  exact ((analyticAt_clog hz).mul
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1/2:ℂ)) z)).cexp

theorem positive_sqrt_analytic (x : ℝ) (hx : 0<x) : AnalyticAt ℝ Real.sqrt x := by
  have hA := (principalRoot_analytic (x:ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).re_ofReal
  apply hA.congr
  filter_upwards [Ioi_mem_nhds hx] with u hu
  rw [principalRoot_real u hu,Complex.ofReal_re]

private theorem CS_real (S0 x : ℝ) : CS S0 (x:ℂ)=(S S0 x:ℂ) := by
  unfold CS S
  push_cast
  rfl

private theorem CS₁_real (S0 x : ℝ) : CS₁ S0 (x:ℂ)=(S₁ S0 x:ℂ) := by
  unfold CS₁ S₁
  push_cast
  rfl

private theorem CRad_real (S0 d x : ℝ) : CRad S0 d (x:ℂ)=(S S0 x^2-d^2:ℝ) := by
  rw [CRad,CS_real]
  push_cast
  rfl

private theorem CB_real (S0 d x : ℝ) (hx : 0<S S0 x^2-d^2) :
    CB S0 d (x:ℂ)=(B S0 d x:ℂ) := by
  rw [CB,CRad_real,principalRoot_real _ hx]
  rfl

private theorem CB₁_real (S0 d x : ℝ) (hx : 0<S S0 x^2-d^2) :
    CB₁ S0 d (x:ℂ)=(B₁ S0 d x:ℂ) := by
  rw [CB₁,CS_real,CS₁_real,CB_real _ _ _ hx,B₁]
  push_cast
  rfl

private theorem CF₁_real (S0 d x : ℝ) (hx : 0<S S0 x^2-d^2) :
    CF₁ S0 d (x:ℂ)=(f₁ S0 d x:ℂ) := by
  rw [CF₁,CB_real _ _ _ hx,CB₁_real _ _ _ hx,f₁]
  push_cast
  rfl

private theorem CZrad_real (S0 d x : ℝ) (hx : 0<S S0 x^2-d^2) :
    CZrad S0 d (x:ℂ)=(1-(B₁ S0 d x)^2-(f₁ S0 d x)^2:ℝ) := by
  rw [CZrad,CB₁_real _ _ _ hx,CF₁_real _ _ _ hx]
  push_cast
  rfl

private theorem CZ₁_real (S0 d x : ℝ) (hx : 0<S S0 x^2-d^2)
    (hz : 0<1-(B₁ S0 d x)^2-(f₁ S0 d x)^2) : CZ₁ S0 d (x:ℂ)=(Z₁ S0 d x:ℂ) := by
  rw [CZ₁,CZrad_real _ _ _ hx,principalRoot_real _ hz]
  rfl

private theorem CS_analytic (S0 : ℝ) (z : ℂ) : AnalyticAt ℂ (CS S0) z := by
  unfold CS
  fun_prop

private theorem CS₁_analytic (S0 : ℝ) (z : ℂ) : AnalyticAt ℂ (CS₁ S0) z := by
  unfold CS₁
  fun_prop

private theorem CZ₁_analytic (S0 d x : ℝ) (_hd : d≠0) (hx : 0<S S0 x^2-d^2)
    (hz : 0<1-(B₁ S0 d x)^2-(f₁ S0 d x)^2) : AnalyticAt ℂ (CZ₁ S0 d) (x:ℂ) := by
  have hrad : AnalyticAt ℂ (CRad S0 d) (x:ℂ) :=
    ((CS_analytic S0 _).pow 2).sub analyticAt_const
  have hB : AnalyticAt ℂ (CB S0 d) (x:ℂ) := by
    have hb : CRad S0 d (x:ℂ) ∈ Complex.slitPlane := by
      rw [CRad_real,Complex.ofReal_mem_slitPlane]
      exact hx
    exact (principalRoot_analytic _ hb).comp hrad
  have hne : CB S0 d (x:ℂ)≠0 := by
    rw [CB_real _ _ _ hx]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hx).ne'
  have hB₁ : AnalyticAt ℂ (CB₁ S0 d) (x:ℂ) :=
    ((CS_analytic S0 _).mul (CS₁_analytic S0 _)).div hB hne
  have hF₁ : AnalyticAt ℂ (CF₁ S0 d) (x:ℂ) := (hB.mul hB₁).div_const
  have hzr : AnalyticAt ℂ (CZrad S0 d) (x:ℂ) :=
    (analyticAt_const.sub (hB₁.pow 2)).sub (hF₁.pow 2)
  have hzS : CZrad S0 d (x:ℂ)∈Complex.slitPlane := by
    rw [CZrad_real _ _ _ hx,Complex.ofReal_mem_slitPlane]
    exact hz
  exact (principalRoot_analytic _ hzS).comp hzr

theorem real_meridian_B_analytic (S0 d x : ℝ) (hx : 0<S S0 x^2-d^2) :
    AnalyticAt ℝ (B S0 d) x := by
  have hS : AnalyticAt ℝ (S S0) x := by unfold S; fun_prop
  have hE : AnalyticAt ℝ (fun u => S S0 u^2-d^2) x :=
    (hS.pow 2).sub analyticAt_const
  exact AnalyticAt.comp (f:=fun u : ℝ=>S S0 u^2-d^2) (positive_sqrt_analytic _ hx) hE

theorem real_meridian_Z_analytic_at (S0 d R x : ℝ) (hd : d ≠ 0) (hR : 0<R)
    (hx : x∈Ioo (-R) R)
    (hTube : ∀ u∈Ioo (-R) R,
      0<S S0 u^2-d^2 ∧ 0<1-(B₁ S0 d u)^2-(f₁ S0 d u)^2) :
    AnalyticAt ℝ (Z S0 d) x := by
  refine real_analytic_primitive_of_holomorphic_jet (Z S0 d) (Z₁ S0 d) (CZ₁ S0 d) x
    (CZ₁_analytic S0 d x hd (hTube x hx).1 (hTube x hx).2) ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    rw [CZ₁_real S0 d u (hTube u hu).1 (hTube u hu).2,Complex.ofReal_re]
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact Z_hasDeriv S0 d R u hu hR (fun w hw => (hTube w hw).1)

theorem actual_meridian_common_analytic_tube (S0 d : ℝ) (hd : d≠0)
    (h0 : 0<S0^2-d^2) :
    ∃ R>0, AnalyticOnNhd ℝ (Z S0 d) (Ioo (-R) R) ∧
      AnalyticOnNhd ℝ (B S0 d) (Ioo (-R) R) ∧ AnalyticOnNhd ℝ (f S0 d) (Ioo (-R) R) ∧
      ∀ x∈Ioo (-R) R, HasDerivAt (Z S0 d) (Z₁ S0 d x) x := by
  obtain ⟨R,hR,h⟩ := meridian_tube_exists S0 d h0
  have hB (x : ℝ) (hx : x ∈ Ioo (-R) R) := real_meridian_B_analytic S0 d x (h x hx).1
  refine ⟨R,hR,fun x hx => real_meridian_Z_analytic_at S0 d R x hd hR hx h,hB,?_,?_⟩
  · intro x hx
    exact (((hB x hx).pow 2).sub analyticAt_const).div_const
  · intro x hx
    exact Z_hasDeriv S0 d R x hx hR (fun u hu => (h u hu).1)

end Meridian

#print axioms real_analytic_primitive_of_holomorphic_jet
#print axioms positive_sqrt_analytic
#print axioms real_meridian_B_analytic
#print axioms real_meridian_Z_analytic_at
#print axioms actual_meridian_common_analytic_tube

end
end SAQG.Sections.Gravity.QuietAnalyticMeridian

