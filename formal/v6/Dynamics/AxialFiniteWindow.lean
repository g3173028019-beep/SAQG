import Dynamics.PressureLineMoments

/-! §24 original windowed positive line contribution. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SAQG.Full.Dynamics.AxialWindow
open PressureLineMoments

private def chart (y t : ℝ) := 4*y/(1-t^2)
private def chartDeriv (y t : ℝ) := 8*y*t/(1-t^2)^2

private theorem chartDen (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [ht.1,ht.2,mul_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1)]

private theorem chart_deriv (y t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (chart y) (chartDeriv y t) t := by
  have H := (hasDerivAt_const t (4*y)).div
    ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)) (chartDen t ht).ne'
  convert H using 1
  · rfl
  · unfold chartDeriv
    simp only [id_eq,Nat.cast_ofNat,zero_mul,sub_zero,mul_one,pow_one,Pi.sub_apply,Pi.pow_apply]
    ring

private theorem chart_strictMono (y : ℝ) (hy : 0 < y) :
    StrictMonoOn (chart y) (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    exact (chart_deriv y t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht₀ : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
    rw [(chart_deriv y t ht₀).deriv]
    unfold chartDeriv
    have hp := ht₀.1
    exact div_pos (mul_pos (mul_pos (by norm_num) hy) hp) (sq_pos_of_pos (chartDen t ht₀))

private theorem chart_image (y : ℝ) (hy : 0 < y) :
    chart y '' Ioo (0:ℝ) 1 = Ioi (4*y) := by
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 4*y < 4*y/(1-t^2)
    apply (lt_div_iff₀ (chartDen t ht)).2
    have hp := mul_pos (by positivity : 0<4*y) (sq_pos_of_pos ht.1)
    nlinarith
  · intro hs
    have hsy : 4*y<s := hs
    have hs₀ : 0<s := by linarith
    have hq : 0<1-4*y/s := sub_pos.2 ((div_lt_one hs₀).2 hsy)
    have hr : 1-4*y/s<1 := by
      have H : 0<4*y/s := by positivity
      linarith
    let t := speed y s
    have ht₀ : 0<t := Real.sqrt_pos.2 hq
    have ht₁ : t<1 := by
      have H := Real.sqrt_lt_sqrt hq.le hr
      simpa [t,speed] using H
    refine ⟨t,⟨ht₀,ht₁⟩,?_⟩
    unfold chart
    have e : t^2 = 1-4*y/s := Real.sq_sqrt hq.le
    rw [e,show 1-(1-4*y/s)=4*y/s by ring]
    field_simp [hy.ne',hs₀.ne']

private theorem speed_chart (y t : ℝ) (hy : 0 < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    speed y (chart y t) = t := by
  have e : 1-4*y/chart y t=t^2 := by
    unfold chart
    field_simp [hy.ne',(chartDen t ht).ne']
    <;> ring
  unfold speed
  rw [e,Real.sqrt_sq_eq_abs,abs_of_nonneg ht.1.le]

private theorem scalar_weight_chart (y t : ℝ) (hy : 0<y) (ht : t ∈ Ioo (0:ℝ) 1) :
    chartDeriv y t*(scalarCut y (chart y t)/(2*Real.pi*(chart y t)^2)) =
    1/(8*Real.pi) - t^2/(8*Real.pi) := by
  unfold scalarCut
  rw [speed_chart y t hy ht]
  unfold chartDeriv chart
  field_simp [hy.ne',ht.1.ne',(chartDen t ht).ne',Real.pi_ne_zero]
  <;> ring

private theorem majorana_weight_chart (y t : ℝ) (hy : 0<y) (ht : t ∈ Ioo (0:ℝ) 1) :
    chartDeriv y t*(majoranaCut y (chart y t)/(2*Real.pi*(chart y t)^2)) =
    t^2/(8*Real.pi) := by
  unfold majoranaCut
  rw [speed_chart y t hy ht]
  unfold chartDeriv chart
  field_simp [hy.ne',(chartDen t ht).ne',Real.pi_ne_zero]
  <;> ring


private theorem chart_image_window (y v : ℝ) (hy : 0<y) (hv : v∈Ioo (0:ℝ) 1) :
    chart y '' Ioo (0:ℝ) v=Ioo (4*y) (chart y v) := by
  have hm : Ioo (0:ℝ) v ⊆ Ioo 0 1 := fun t ht => ⟨ht.1,ht.2.trans hv.2⟩
  have hi := chart_strictMono y hy
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hl : chart y t∈Ioi (4*y) := by
      rw [← chart_image y hy]
      exact ⟨t,hm ht,rfl⟩
    exact ⟨hl,hi (hm ht) hv ht.2⟩
  · intro hs
    have H : s∈chart y '' Ioo (0:ℝ) 1 := by rw [chart_image y hy]; exact hs.1
    rcases H with ⟨t,ht,rfl⟩
    refine ⟨t,⟨ht.1,?_⟩,rfl⟩
    exact lt_of_not_ge (fun ht' => (hi.monotoneOn hv ht ht').not_gt hs.2)

def finiteWindowMoment (f : ℝ→ℝ) (y v : ℝ) :=
    ∫ s in Ioo (4*y) (chart y v), f s/(2*Real.pi*s^2)

private theorem finiteWindow_substitution (f : ℝ→ℝ) (y v : ℝ)
    (hy : 0<y) (hv : v∈Ioo (0:ℝ) 1) :
    finiteWindowMoment f y v =
      ∫ t in Ioo (0:ℝ) v,chartDeriv y t*(f (chart y t)/(2*Real.pi*(chart y t)^2)) := by
  unfold finiteWindowMoment
  have hm : Ioo (0:ℝ) v ⊆ Ioo 0 1 := fun t ht => ⟨ht.1,ht.2.trans hv.2⟩
  rw [← chart_image_window y v hy hv,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (chart_deriv y t (hm ht)).hasDerivWithinAt) ((chart_strictMono y hy).mono hm).injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have h₀ : 0≤chartDeriv y t := by
    unfold chartDeriv
    have hh := ht.1
    positivity
  simp [abs_of_nonneg h₀,smul_eq_mul]

theorem literal_finite_axial_window (y v : ℝ) (hy : 0<y) (hv : v∈Ioo (0:ℝ) 1) :
    finiteWindowMoment (scalarCut y) y v=(v-v^3/3)/(8*Real.pi) ∧
    finiteWindowMoment (majoranaCut y) y v=v^3/(24*Real.pi) := by
  have hm {t : ℝ} (ht : t∈Ioo (0:ℝ) v) : t∈Ioo (0:ℝ) 1 := ⟨ht.1,ht.2.trans hv.2⟩
  constructor
  · rw [finiteWindow_substitution _ _ _ hy hv]
    calc
      _ = ∫ t in Ioo (0:ℝ) v, 1/(8*Real.pi)-t^2/(8*Real.pi) :=
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => scalar_weight_chart y t hy (hm ht))
      _ = _ := by
        have hc : Continuous (fun t : ℝ => t^2/(8*Real.pi)) := by fun_prop
        have h₀ : IntervalIntegrable (fun _ : ℝ => 1/(8*Real.pi)) volume 0 v :=
          intervalIntegrable_const
        have h₂ : IntervalIntegrable (fun t : ℝ => t^2/(8*Real.pi)) volume 0 v :=
          hc.intervalIntegrable 0 v
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hv.1.le,
          intervalIntegral.integral_sub h₀ h₂,
          intervalIntegral.integral_const,intervalIntegral.integral_div,integral_pow]
        simp
        ring
  · rw [finiteWindow_substitution _ _ _ hy hv]
    calc
      _ = ∫ t in Ioo (0:ℝ) v,t^2/(8*Real.pi) :=
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => majorana_weight_chart y t hy (hm ht))
      _ = _ := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hv.1.le,
          intervalIntegral.integral_div,integral_pow]
        simp
        ring

#print axioms literal_finite_axial_window
end SAQG.Full.Dynamics.AxialWindow
