import Gravity.Section27QuietAreaSupport
import Gravity.Section27PulseConsequencesAnalytic
import Gravity.Section27ConcreteProfile

/-! An actual nonnegative time-slice readout supported strictly inside any
one of the four selected caps. It has a smooth expression in its actual cap
chart, is zero on the others/outside the chart, and its mean is positive
in the literal quiet-area measure. This is prescribed source data, not
a claimed solution to the contrast Poisson equation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
open Set Topology MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

local instance : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance : BorelSpace FourCoreScreen := ⟨rfl⟩

theorem actual_old_corner_chart_radius {a b R : ℝ} (ha : 0<a) (hb : 0<b)
    (hR : 0≤R) (hA : R≤a^2) (hB : R≤b^2) (s t : Bool)
    (p : {z : DoubleRect a b // actual_corner_dist_sq a b s t z≤R}) :
    cornerRad (original_corner_patch_to_disk ha hb hR hA hB s t p).val =
      actual_corner_dist_sq a b s t p.val := by
  obtain ⟨q,rfl⟩ := (actualPlaceCorner_bijective ha hb hA hB s t).surjective p
  have hc :
      original_corner_patch_to_disk ha hb hR hA hB s t
        (actualPlaceCorner ha hb hA hB s t q) = actualCornerSquare hR q := by
    let E := Equiv.ofBijective (actualPlaceCorner ha hb hA hB s t)
      (actualPlaceCorner_bijective ha hb hA hB s t)
    change (actual_folded_corner_disk_homeomorphism hR) (E.symm (E q)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hc]
  refine Quotient.inductionOn q ?_
  rintro ⟨m,z⟩
  change Real.sqrt (cornerNormSq (rawCornerSquare m z.val)) =
    cornerNormSq (rectangleToCorner s t (placeCornerPoint ha hb hA hB s t z))
  rw [actual_corner_coordinate_preserved,actual_raw_corner_normSq,
    Real.sqrt_sq (show 0≤cornerNormSq z.val from add_nonneg (sq_nonneg _) (sq_nonneg _))]

private theorem cutoff_fit_closed : resolvedCutoffSquare≤(8:ℝ)^2 := by
  unfold resolvedCutoffSquare
  have hpos : 0≤concreteWeldRadius 4 := by
    rw [concreteWeldRadius_collar _ (by norm_num)]
    linarith only [concreteWeldIntercept_bounds.1]
  exact pow_le_pow_left₀ hpos (concreteWeldRadius_outer_bound.trans (by norm_num)) 2

theorem actual_cap_chart_old_distance (v : Bool×Bool) (z : CornerDisc 4) :
    actual_corner_dist_sq 8 8 v.1 v.2 (((actual_four_core_screen_chart v.1 v.2).symm z).val) =
      (concreteWeldRadius (cornerRad z.val))^2 := by
  have hR : 0≤resolvedCutoffSquare := sq_nonneg _
  let E := original_corner_patch_to_disk (a:=8) (b:=8) (R:=resolvedCutoffSquare)
    (by norm_num) (by norm_num) hR cutoff_fit_closed cutoff_fit_closed v.1 v.2
  have hE : actual_four_core_screen_chart v.1 v.2 =
      E.trans actual_cap_disk_to_old_corner_homeomorphism.symm := rfl
  let p := (actual_four_core_screen_chart v.1 v.2).symm z
  have he : E p = actual_cap_disk_to_old_corner_homeomorphism z := by
    unfold p
    rw [hE]
    exact E.apply_symm_apply _
  have hr := actual_old_corner_chart_radius (a:=8) (b:=8) (R:=resolvedCutoffSquare)
    (by norm_num) (by norm_num) hR cutoff_fit_closed cutoff_fit_closed v.1 v.2 p
  change cornerRad (E p).val=actual_corner_dist_sq 8 8 v.1 v.2 p.val at hr
  rw [he] at hr
  change actual_corner_dist_sq 8 8 v.1 v.2 p.val=_
  rw [←hr]
  exact actual_cap_disk_weld_radius z.val

def concreteCoreReadout (v : Bool×Bool) (p : FourCoreScreen) : ℝ :=
  Real.smoothTransition (1-actual_corner_dist_sq 8 8 v.1 v.2 p)

theorem actual_concrete_core_readout_continuous (v : Bool×Bool) :
    Continuous (concreteCoreReadout v) :=
  Real.smoothTransition.continuous.comp
    (continuous_const.sub (actual_corner_dist_sq_continuous 8 8 v.1 v.2))

theorem actual_concrete_core_readout_bounds (v : Bool×Bool) (p : FourCoreScreen) :
    0≤concreteCoreReadout v p ∧ concreteCoreReadout v p≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actual_concrete_core_readout_cap_formula (v : Bool×Bool) (z : CornerDisc 4) :
    concreteCoreReadout v (((actual_four_core_screen_chart v.1 v.2).symm z).val) =
      Real.smoothTransition (1-cornerNormSq z.val) := by
  unfold concreteCoreReadout
  rw [actual_cap_chart_old_distance]
  by_cases h : cornerRad z.val ≤ 1
  · rw [concreteWeldRadius_interior _ h, cornerRad,
      Real.sq_sqrt (show 0≤cornerNormSq z.val from add_nonneg (sq_nonneg _) (sq_nonneg _))]
  · have hr : 1<cornerRad z.val := lt_of_not_ge h
    have hW : 1<concreteWeldRadius (cornerRad z.val) := by
      have hM := concreteWeldRadius_increasing hr
      rw [concreteWeldRadius_interior 1 le_rfl] at hM
      exact hM
    have hD : 1<cornerNormSq z.val := by
      have hq : (1:ℝ)^2 < (Real.sqrt (cornerNormSq z.val))^2 :=
        (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg (cornerNormSq z.val))).2 hr
      simpa only [one_pow,Real.sq_sqrt (show 0≤cornerNormSq z.val from
        add_nonneg (sq_nonneg _) (sq_nonneg _))] using hq
    have hWs : (1:ℝ)^2 < (concreteWeldRadius (cornerRad z.val))^2 :=
      (sq_lt_sq₀ zero_le_one (zero_lt_one.trans hW).le).2 hW
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hWs]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [hD])]

theorem actual_concrete_core_readout_smooth_cap_expression :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ×ℝ => Real.smoothTransition (1-cornerNormSq z)) := by
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ×ℝ => 1-cornerNormSq z) := by
    unfold cornerNormSq
    fun_prop
  exact Real.smoothTransition.contDiff.comp hF

theorem actual_concrete_core_readout_dark_outside (v : Bool×Bool) (p : FourCoreScreen)
    (h : p∉actualQuietCapPatch v) : concreteCoreReadout v p=0 := by
  have h₁ : (1:ℝ)≤resolvedCutoffSquare := by
    unfold resolvedCutoffSquare
    rw [concreteWeldRadius_collar _ (by norm_num)]
    nlinarith only [concreteWeldIntercept_bounds.1, sq_nonneg concreteWeldIntercept]
  have h₂ : resolvedCutoffSquare<actual_corner_dist_sq 8 8 v.1 v.2 p := lt_of_not_ge h
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem actual_concrete_core_readout_one_at_centre (v : Bool×Bool) :
    ∃ p, p∈actualQuietCapPatch v ∧ concreteCoreReadout v p=1 := by
  let z : CornerDisc 4 := ⟨(0,0),by norm_num [cornerNormSq]⟩
  let p := (actual_four_core_screen_chart v.1 v.2).symm z
  refine ⟨p.val,p.property,?_⟩
  rw [actual_concrete_core_readout_cap_formula]
  simpa [z,cornerNormSq] using Real.smoothTransition.one_of_one_le (show (1:ℝ)≤1 from le_rfl)

theorem actual_concrete_core_readout_integrable (v : Bool×Bool) :
    Integrable (concreteCoreReadout v) actualFourCoreQuietArea := by
  have hc : Integrable (fun _ : FourCoreScreen=>(1:ℝ)) actualFourCoreQuietArea := integrable_const _
  apply hc.mono' (actual_concrete_core_readout_continuous v).aestronglyMeasurable
  exact ae_of_all _ (fun p=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (actual_concrete_core_readout_bounds v p).1]
    exact (actual_concrete_core_readout_bounds v p).2)

theorem actual_concrete_core_readout_positive_mean (v : Bool×Bool) :
    0<quietMean actualFourCoreQuietArea (concreteCoreReadout v) := by
  obtain ⟨p,_,hp⟩ := actual_concrete_core_readout_one_at_centre v
  have hpos : 0<concreteCoreReadout v p := by rw [hp]; norm_num
  exact actual_open_positive_mean_of_nonzero_pulse actualFourCoreQuietArea
    (concreteCoreReadout v) actual_four_core_quiet_area_positive
    (actual_concrete_core_readout_continuous v) (actual_concrete_core_readout_integrable v)
    (fun p=>(actual_concrete_core_readout_bounds v p).1) hpos

#print axioms actual_old_corner_chart_radius
#print axioms actual_cap_chart_old_distance
#print axioms actual_concrete_core_readout_cap_formula
#print axioms actual_concrete_core_readout_smooth_cap_expression
#print axioms actual_concrete_core_readout_dark_outside
#print axioms actual_concrete_core_readout_one_at_centre
#print axioms actual_concrete_core_readout_positive_mean
end SAQG.Full.Gravity.ProductScreen
