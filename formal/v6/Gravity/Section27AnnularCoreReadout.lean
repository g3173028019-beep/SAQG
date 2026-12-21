import Gravity.Section27ConcreteCoreReadout
import Gravity.Section27ExplicitPulse

/-! A second actual one-core pulse, now chosen annular and identically zero
near every original cap centre. This gives a genuinely constant physical
mean-subtracted source near each branch point in the pillowcase plan.
It retains the same constructed quiet-area mean and positive temporal
area law. No global contrast solver is claimed. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Set Topology Filter MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

local instance annularCoreBorelMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance annularCoreBorelSpace : BorelSpace FourCoreScreen := ⟨rfl⟩

def annularCutoff (d : ℝ) : ℝ :=
  Real.smoothTransition (d-1/16)*Real.smoothTransition (1-d)

def concreteAnnularCoreReadout (v : Bool×Bool) (p : FourCoreScreen) : ℝ :=
  annularCutoff (actual_corner_dist_sq 8 8 v.1 v.2 p)

theorem actual_annular_cutoff_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) annularCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem actual_annular_cutoff_zero_inner_or_outer {d : ℝ}
    (h : d≤1/16 ∨ 1≤d) : annularCutoff d=0 := by
  rcases h with h|h
  · rw [annularCutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_mul]
  · rw [annularCutoff,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

theorem actual_annular_core_readout_cap_formula (v : Bool×Bool) (z : CornerDisc 4) :
    concreteAnnularCoreReadout v (((actual_four_core_screen_chart v.1 v.2).symm z).val) =
      annularCutoff (cornerNormSq z.val) := by
  rw [concreteAnnularCoreReadout,actual_cap_chart_old_distance]
  by_cases h : cornerRad z.val≤1
  · rw [concreteWeldRadius_interior _ h,cornerRad,
      Real.sq_sqrt (show 0≤cornerNormSq z.val from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  · have hr : 1<cornerRad z.val := lt_of_not_ge h
    have hw : 1<concreteWeldRadius (cornerRad z.val) := by
      have hh := concreteWeldRadius_increasing hr
      rwa [concreteWeldRadius_interior 1 le_rfl] at hh
    have h₁ : (1:ℝ)^2<(concreteWeldRadius (cornerRad z.val))^2 :=
      (sq_lt_sq₀ zero_le_one (zero_lt_one.trans hw).le).2 hw
    have h₂ : (1:ℝ)^2<(Real.sqrt (cornerNormSq z.val))^2 :=
      (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).2 hr
    simp only [one_pow,Real.sq_sqrt (show 0≤cornerNormSq z.val from
      add_nonneg (sq_nonneg _) (sq_nonneg _))] at h₁ h₂
    rw [actual_annular_cutoff_zero_inner_or_outer (Or.inr h₁.le),
      actual_annular_cutoff_zero_inner_or_outer (Or.inr h₂.le)]

theorem actual_annular_core_readout_smooth_cap_expression :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ×ℝ=>annularCutoff (cornerNormSq z)) :=
  actual_annular_cutoff_contDiff.comp (by unfold cornerNormSq; fun_prop)

theorem actual_annular_core_readout_continuous (v : Bool×Bool) :
    Continuous (concreteAnnularCoreReadout v) :=
  actual_annular_cutoff_contDiff.continuous.comp (actual_corner_dist_sq_continuous 8 8 v.1 v.2)

theorem actual_annular_core_readout_bounds (v : Bool×Bool) (p : FourCoreScreen) :
    0≤concreteAnnularCoreReadout v p ∧ concreteAnnularCoreReadout v p≤1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩
  unfold concreteAnnularCoreReadout annularCutoff
  have hc := mul_le_mul (Real.smoothTransition.le_one
      (actual_corner_dist_sq 8 8 v.1 v.2 p-1/16))
    (Real.smoothTransition.le_one (1-actual_corner_dist_sq 8 8 v.1 v.2 p))
    (Real.smoothTransition.nonneg _) zero_le_one
  simpa only [one_mul] using hc

private theorem cutoff_gt_one : (1:ℝ)<resolvedCutoffSquare := by
  unfold resolvedCutoffSquare
  rw [concreteWeldRadius_collar _ (by norm_num)]
  nlinarith only [concreteWeldIntercept_bounds.1,sq_nonneg concreteWeldIntercept]

theorem actual_annular_core_readout_dark_outside (v : Bool×Bool) (p : FourCoreScreen)
    (h : p∉actualQuietCapPatch v) : concreteAnnularCoreReadout v p=0 :=
  actual_annular_cutoff_zero_inner_or_outer (Or.inr (cutoff_gt_one.le.trans (lt_of_not_ge h).le))

def actualCoreCentre (v : Bool×Bool) : FourCoreScreen :=
  ((actual_four_core_screen_chart v.1 v.2).symm ⟨(0,0),by norm_num [cornerNormSq]⟩).val

theorem actual_measured_core_centre_old_distance (v : Bool×Bool) :
    actual_corner_dist_sq 8 8 v.1 v.2 (actualCoreCentre v)=0 := by
  unfold actualCoreCentre
  rw [actual_cap_chart_old_distance]
  have hzero : cornerRad (0,0)=0 := by norm_num [cornerRad,cornerNormSq]
  change (concreteWeldRadius (cornerRad (0,0)))^2=0
  rw [hzero,concreteWeldRadius_interior 0 (by norm_num)]
  norm_num

theorem actual_annular_core_readout_zero_near_every_centre (v w : Bool×Bool) :
    ∀ᶠ p in 𝓝 (actualCoreCentre w), concreteAnnularCoreReadout v p=0 := by
  by_cases h : w=v
  · subst w
    have ho : IsOpen {p : FourCoreScreen | actual_corner_dist_sq 8 8 v.1 v.2 p<1/16} :=
      original_corner_strict_interior_is_open 8 8 (1/16) v.1 v.2
    have hc : actualCoreCentre v∈{p | actual_corner_dist_sq 8 8 v.1 v.2 p<1/16} := by
      change actual_corner_dist_sq 8 8 v.1 v.2 (actualCoreCentre v)<1/16
      rw [actual_measured_core_centre_old_distance]
      norm_num
    filter_upwards [ho.mem_nhds hc] with p hp
    exact actual_annular_cutoff_zero_inner_or_outer (Or.inl
      (le_of_lt (show actual_corner_dist_sq 8 8 v.1 v.2 p<1/16 from hp)))
  · have ho : IsOpen {p : FourCoreScreen |
        actual_corner_dist_sq 8 8 w.1 w.2 p<resolvedCutoffSquare} :=
      original_corner_strict_interior_is_open 8 8 resolvedCutoffSquare w.1 w.2
    have hc : actualCoreCentre w∈{p | actual_corner_dist_sq 8 8 w.1 w.2 p<resolvedCutoffSquare} := by
      change actual_corner_dist_sq 8 8 w.1 w.2 (actualCoreCentre w)<resolvedCutoffSquare
      rw [actual_measured_core_centre_old_distance]
      exact zero_lt_one.trans cutoff_gt_one
    filter_upwards [ho.mem_nhds hc] with p hp
    have hp' : p∈actualQuietCapPatch w :=
      le_of_lt (show actual_corner_dist_sq 8 8 w.1 w.2 p<resolvedCutoffSquare from hp)
    exact actual_annular_core_readout_dark_outside v p (fun hv=>
      Set.disjoint_left.mp (actual_quiet_cap_patch_disjoint w v h) hp' hv)

theorem actual_annular_core_readout_has_positive_point (v : Bool×Bool) :
    ∃ p, 0<concreteAnnularCoreReadout v p := by
  let z : CornerDisc 4 := ⟨(1/2,0),by norm_num [cornerNormSq]⟩
  refine ⟨((actual_four_core_screen_chart v.1 v.2).symm z).val,?_⟩
  rw [actual_annular_core_readout_cap_formula]
  have hd : cornerNormSq z.val=1/4 := by norm_num [z,cornerNormSq]
  rw [hd]
  exact mul_pos (Real.smoothTransition.pos_of_pos (by norm_num))
    (Real.smoothTransition.pos_of_pos (by norm_num))

theorem actual_annular_core_readout_positive_mean (v : Bool×Bool) :
    0<quietMean actualFourCoreQuietArea (concreteAnnularCoreReadout v) := by
  have hh : Integrable (concreteAnnularCoreReadout v) actualFourCoreQuietArea := by
    have hc : Integrable (fun _ : FourCoreScreen=>(1:ℝ)) actualFourCoreQuietArea :=
      integrable_const _
    apply hc.mono' (actual_annular_core_readout_continuous v).aestronglyMeasurable
    exact ae_of_all _ (fun p=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (actual_annular_core_readout_bounds v p).1]
      exact (actual_annular_core_readout_bounds v p).2)
  obtain ⟨p,hp⟩ := actual_annular_core_readout_has_positive_point v
  exact actual_open_positive_mean_of_nonzero_pulse actualFourCoreQuietArea
    (concreteAnnularCoreReadout v) actual_four_core_quiet_area_positive
    (actual_annular_core_readout_continuous v) hh
    (fun p=>(actual_annular_core_readout_bounds v p).1) hp

def concreteAnnularPulse (F : ℝ) (v : Bool×Bool) (u : ℝ) (p : FourCoreScreen) : ℝ :=
  uniformPulseReadout F ⟨u,0,0,0⟩ /
    quietMean actualFourCoreQuietArea (concreteAnnularCoreReadout v) * concreteAnnularCoreReadout v p

theorem actual_annular_pulse_constant_contrast_near_every_centre
    (F : ℝ) (v w : Bool×Bool) (u : ℝ) :
    ∀ᶠ p in 𝓝 (actualCoreCentre w),
      concreteAnnularPulse F v u p-quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u) =
        -quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u) := by
  filter_upwards [actual_annular_core_readout_zero_near_every_centre v w] with p hp
  simp [concreteAnnularPulse,hp]

theorem original_actual_annular_pulse_solves_area_equation (F : ℝ) (v : Bool×Bool)
    (u : ℝ) (hu : u<2) :
    -4*F*explicitPulseA u*deriv (deriv explicitPulseA) u =
      quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u) := by
  let m := quietMean actualFourCoreQuietArea (concreteAnnularCoreReadout v)
  let w := uniformPulseReadout F ⟨u,0,0,0⟩
  have hn : quietMean actualFourCoreQuietArea (concreteAnnularPulse F v u)=w := by
    calc
      _ = (w/m)*m := by
        change (∫ p,(w/m)*concreteAnnularCoreReadout v p ∂actualFourCoreQuietArea)/
          quietArea actualFourCoreQuietArea = _
        rw [integral_const_mul,mul_div_assoc]
        rfl
      _ = w := div_mul_cancel₀ w (actual_annular_core_readout_positive_mean v).ne'
  rw [hn,explicitPulseA_physical_accel u hu]
  unfold w uniformPulseReadout
  dsimp
  ring

#print axioms actual_annular_core_readout_cap_formula
#print axioms actual_annular_core_readout_smooth_cap_expression
#print axioms actual_annular_core_readout_zero_near_every_centre
#print axioms actual_annular_core_readout_has_positive_point
#print axioms actual_annular_core_readout_positive_mean
#print axioms actual_annular_pulse_constant_contrast_near_every_centre
#print axioms original_actual_annular_pulse_solves_area_equation
end SAQG.Full.Gravity.ProductScreen
