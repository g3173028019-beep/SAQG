import Gravity.Section27PillowArbitraryActualInverse
import Gravity.Section27CapIsothermalOperator

/-! General actual cap source, joint lift in registered isothermal
coordinates, equality of scalar values, and classical PDE on the
regular cap interior. The apex is kept separate. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Filter Function Complex InnerProductSpace Laplacian
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1300000
local instance pillowGeneralCapMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def generalPillowCapInput (U : SpaceTime→ℝ) (w : Bool×Bool) (p : ℝ × ℂ) : ℝ :=
  U (p.1,pillowOrientedPlane w p.2)

def generalPillowCapOutput (H : ℝ×FourCoreScreen→ℝ) (w : Bool×Bool) (p : ℝ × ℂ) : ℝ :=
  actualPillowIsoScalar (fun q=>H (p.1,q)) w p.2

private theorem normSqContinuous : Continuous Complex.normSq := by
  rw [show (Complex.normSq : ℂ→ℝ)=(fun z=>‖z‖^2) from funext normSq_eq_norm_sq]
  exact continuous_norm.pow 2

private theorem pairNorm (z : ℂ) : cornerRad (branchPair z)=‖z‖ := by
  change Real.sqrt (z.re^2+z.im^2)=‖z‖
  rw [show z.re^2+z.im^2=normSq z by simp [normSq_apply,pow_two],normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)]

theorem actual_general_cap_point_inside (w : Bool×Bool) (z : ℂ) (B : ‖z‖<resolvedCutoffSquare) :
    cornerRad (actualPillowIsoPoint w z)<4 := by
  apply actual_cap_isothermal_radius_increasing.lt_iff_lt.mp
  rw [←actual_cap_isothermal_chart_radius]
  change cornerRad (isothermalCapChart
    (actualCapIsothermalEquiv.symm (cornerScale isoWeldScale (branchPair z)))) < isothermalRadius 4
  rw [show isothermalCapChart (actualCapIsothermalEquiv.symm
      (cornerScale isoWeldScale (branchPair z)))=cornerScale isoWeldScale (branchPair z)
        from actualCapIsothermalEquiv.apply_symm_apply _,
    corner_scale_rad _ isoWeldScale_pos.le,pairNorm,actual_cap_isothermal_radius_weld_collar 4 (by norm_num)]
  exact mul_lt_mul_of_pos_left B isoWeldScale_pos

theorem actual_general_cap_coordinate_joint_smooth (w : Bool×Bool) :
    ContDiff ℝ ∞ (actualPillowIsoPoint w) := by
  unfold actualPillowIsoPoint
  have B : ContDiff ℝ ∞ branchPair := Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
  have S : ContDiff ℝ ∞ (cornerScale isoWeldScale) := by unfold cornerScale; fun_prop
  exact actual_cap_iso_inverse_smooth.comp (S.comp B)

theorem actual_general_cap_iso_source_joint_smooth
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (I : Set ℝ) (IO : IsOpen I)
    (S : ActualTimeNativeSmooth I P) (w : Bool×Bool) :
    ContDiffOn ℝ ∞ (actualGeneralPillowIsoSource F P w)
      (I ×ˢ Metric.ball (0:ℂ) resolvedCutoffSquare) := by
  have C := actual_general_cap_coordinate_joint_smooth w
  let h : ℝ × ℂ→ℝ×(ℝ×ℝ) := fun p=>(p.1,actualPillowIsoPoint w p.2)
  have HC : ContDiff ℝ ∞ h := contDiff_fst.prodMk (C.comp contDiff_snd)
  have HM := actual_native_time_mean_smooth_on_same_measure
    original_actual_pillow_all_integrable_unit_square P I IO S
  have W : ContDiff ℝ ∞ (fun z=>capConformalWeight (cornerRad (actualPillowIsoPoint w z))) :=
    actual_cap_cartesian_conformal_weight_smooth.comp C
  have A : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>P (p.1,capCartesianToScreen w (actualPillowIsoPoint w p.2)))
      (I ×ˢ Metric.ball (0:ℂ) resolvedCutoffSquare) := by
    intro a E
    have X : ‖a.2‖<resolvedCutoffSquare := by simpa [Metric.mem_ball,dist_zero_right] using E.2
    have B := S (.cap w) a.1 E.1 (actualPillowIsoPoint w a.2)
      (actual_general_cap_point_inside w a.2 X)
    exact (B.comp a HC.contDiffAt).contDiffWithinAt
  exact (((A.sub (HM.comp contDiff_fst.contDiffOn (fun _ Z=>Z.1))).div_const F).neg).mul
    (contDiffOn_const.mul (((W.comp contDiff_snd).pow 2).contDiffOn))

theorem actual_general_cap_input_joint_smooth (U : SpaceTime→ℝ) (I : Set ℝ)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane))) (w : Bool×Bool) :
    ContDiffOn ℝ ∞ (generalPillowCapInput U w) (I ×ˢ (univ : Set ℂ)) := by
  have CT : ContDiff ℝ ∞ (pillowOrientedPlane w) := by
    rw [show pillowOrientedPlane w = pillowFrame (pillowPlaneCentre w) 32 ∘ pillowReflect w
      from funext (pillow_oriented_plane_affine w)]
    exact (contDiff_const.add (pillowComplexToPlane.contDiff.const_smul _)).comp
      (pillowReflect w).contDiff
  exact C.comp (contDiff_fst.prodMk (CT.comp contDiff_snd)).contDiffOn
    (fun p H=>⟨H.1,mem_univ _⟩)

theorem actual_general_cap_pullback_value (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (t : ℝ) (Q : ∀ x, H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (w : Bool×Bool) (z : ℂ) (B : normSq z≤resolvedCutoffSquare) :
    generalPillowCapInput U w (t,z)=generalPillowCapOutput H w (t,z^2) :=
  actual_pillow_iso_scalar_proper_readback (fun x=>U (t,x)) (fun x=>H (t,x)) Q w z B

theorem actual_general_cap_pullback_pde (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ)
    (t : ℝ) (C : ContDiff ℝ ∞ (fun x=>U (t,x)))
    (L : ∀ x, rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (w : Bool×Bool) (z : ℂ) (B : normSq z≤resolvedCutoffSquare) :
    Δ (fun y=>generalPillowCapInput U w (t,y)) z=
      pillowLiftDensity (fun y=>actualGeneralPillowIsoSource F P w (t,y)) z :=
  (actual_pillow_oriented_plane_laplacian (fun x=>U (t,x)) (C.of_le (by simp)) w z).trans
    ((L _).trans (actual_general_rhs_native_cap_exact F P w t z B))

theorem original_actual_general_cap_regular_joint_pde
    (F : ℝ) (P : ℝ×FourCoreScreen→ℝ) (U : SpaceTime→ℝ) (H : ℝ×FourCoreScreen→ℝ)
    (I : Set ℝ) (IO : IsOpen I)
    (C : ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)))
    (C₀ : ∀ t∈I,ContDiff ℝ ∞ (fun x=>U (t,x)))
    (Q : ∀ t∈I,∀ x,H (t,actualPillowPhysicalCover (wrap x))=U (t,x))
    (L : ∀ t∈I,∀ x,rectangularLap pillowPeriods (fun y=>U (t,y)) x=actualGeneralPillowRHS F P (t,x))
    (t : ℝ) (T : t∈I) (w : Bool×Bool) (y : ℂ) (Y : ‖y‖<resolvedCutoffSquare) (NZ : y≠0) :
    ContDiffAt ℝ ∞ (generalPillowCapOutput H w) (t,y) ∧
      Δ (fun z=>generalPillowCapOutput H w (t,z)) y=actualGeneralPillowIsoSource F P w (t,y) := by
  obtain ⟨z,J⟩ := IsAlgClosed.exists_pow_nat_eq y zero_lt_two
  have N : z≠0 := fun Z=>NZ (by rw [←J,Z]; norm_num)
  have P₀ : normSq z<resolvedCutoffSquare := by rwa [normSq_eq_norm_sq,←norm_pow,J]
  let u := generalPillowCapInput U w
  let h := generalPillowCapOutput H w
  have UC : ContDiffAt ℝ ∞ u (t,z) :=
    (actual_general_cap_input_joint_smooth U I C w).contDiffAt ((IO.prod isOpen_univ).mem_nhds
      (show (t,z)∈I ×ˢ (univ : Set ℂ) from ⟨T,mem_univ _⟩))
  have Q₀ : ∀ᶠ y in 𝓝 z, normSq y≤resolvedCutoffSquare := by
    filter_upwards [normSqContinuous.continuousAt (Iio_mem_nhds P₀)] with y Y'
    exact (show normSq y<resolvedCutoffSquare from Y').le
  have V : u =ᶠ[𝓝 (t,z)] (fun a=>h (a.1,a.2^2)) := by
    filter_upwards [continuous_fst.continuousAt (IO.mem_nhds T),
      continuous_snd.continuousAt Q₀] with a Ta A
    exact actual_general_cap_pullback_value U H a.1 (Q a.1 Ta) w a.2 A
  have HS := actual_joint_regular_square_descent u h t z N UC V
  rw [J] at HS
  refine ⟨HS,?_⟩
  have Us : ContDiffAt ℝ ∞ (fun y=>u (t,y)) z :=
    UC.comp z (contDiff_const.prodMk contDiff_id).contDiffAt
  have Es : (fun z=>u (t,z)) =ᶠ[𝓝 z] ((fun y=>h (t,y)) ∘ pillowSquare) :=
    Q₀.mono fun x X=>actual_general_cap_pullback_value U H t (Q t T) w x X
  have A := (actual_square_local_inverse_regular_readback _ _ z N Us Es).2
  have B := actual_general_cap_pullback_pde F P U t (C₀ t T) (L t T) w z P₀.le
  change Δ (fun z=>u (t,z)) z=(4*normSq z)*actualGeneralPillowIsoSource F P w (t,z^2) at B
  have D := A.symm.trans B
  rw [J] at D
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (normSq_pos.2 N).ne') D

#print axioms actual_general_cap_iso_source_joint_smooth
#print axioms actual_general_cap_input_joint_smooth
#print axioms actual_general_cap_pullback_value
#print axioms actual_general_cap_pullback_pde
#print axioms original_actual_general_cap_regular_joint_pde
end
end SAQG.Full.Gravity.ProductScreen

