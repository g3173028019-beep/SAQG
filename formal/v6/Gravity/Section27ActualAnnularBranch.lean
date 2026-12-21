import Gravity.Section27AnnularCoreReadout
import Gravity.Section27CapIsothermalChart
import Gravity.Section27LocalPoissonDescent

/-! The analytic square-branch bridge uses the actual resolved four-core
screen and actual measured annular source. In the collar its original
Cartesian square is the same complex branch; at the centre the cap's
isothermal metric is exactly flat and the centred RHS is locally constant. -/
namespace SAQG.Full.Gravity.ProductScreen
open Complex Laplacian Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000
local instance annularBranchMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen

def branchPair (z : ℂ) : ℝ×ℝ := (z.re,z.im)

theorem actual_complex_square_is_old_corner_square (z : ℂ) :
    unfoldedCornerSquare (branchPair z)=branchPair (pillowSquare z) := by
  apply Prod.ext <;> simp [pillowSquare,branchPair,unfoldedCornerSquare,pow_two,
    Complex.mul_re,Complex.mul_im]; ring

theorem actual_isothermal_weld_uses_scaled_complex_square (q : ℝ×ℝ) (z : ℂ)
    (R : 3≤cornerRad q) (W : actual_cap_disk_weld q=unfoldedCornerSquare (branchPair z)) :
    isothermalCapChart q=cornerScale isoWeldScale (branchPair (pillowSquare z)) := by
  rw [actual_cap_isothermal_chart_weld q R,W,actual_complex_square_is_old_corner_square]

theorem actual_isothermal_cap_centre_unit_weight (r : ℝ) (H : r≤1) :
    capConformalWeight r=1 := by
  unfold capConformalWeight
  by_cases R : r≤0
  · rw [ite_eq_left R]
  · rw [ite_eq_right R,isothermalRadius_at_centre r H]
    have E : capRadiusProfile r=r :=
      core_exact_centre actualSmoothUnitCore (1/2) r (le_of_not_ge R) H
    rw [E,div_self (ne_of_gt (lt_of_not_ge R))]

private def localBranchArg (z : ℂ) : CornerDisc 4 :=
  if h : cornerNormSq (branchPair z)≤(4:ℝ)^2 then ⟨branchPair z,h⟩
  else ⟨(0,0),by norm_num [cornerNormSq]⟩

private theorem branchPair_continuous : Continuous branchPair :=
  Complex.continuous_re.prodMk Complex.continuous_im

private theorem branch_radius_lt_one_near_zero :
    ∀ᶠ z in 𝓝 (0:ℂ), cornerRad (branchPair z)<1 := by
  have C : Continuous (fun z=>cornerNormSq (branchPair z)) := by
    unfold cornerNormSq
    exact (branchPair_continuous.fst.pow 2).add (branchPair_continuous.snd.pow 2)
  have R := Real.continuous_sqrt.comp C
  have N : (fun z=>cornerRad (branchPair z)) 0<1 := by
    norm_num [cornerRad,cornerNormSq,branchPair]
  exact R.continuousAt (Iio_mem_nhds N)

private theorem localBranchArg_continuousAt : ContinuousAt localBranchArg 0 := by
  have F : ∀ᶠ z in 𝓝 (0:ℂ), cornerNormSq (branchPair z)≤(4:ℝ)^2 := by
    have C : Continuous (fun z=>cornerNormSq (branchPair z)) := by
      unfold cornerNormSq
      exact (branchPair_continuous.fst.pow 2).add (branchPair_continuous.snd.pow 2)
    have N : (fun z=>cornerNormSq (branchPair z)) 0<(4:ℝ)^2 := by
      norm_num [cornerNormSq,branchPair]
    have E : ∀ᶠ z in 𝓝 (0:ℂ), cornerNormSq (branchPair z)<(4:ℝ)^2 :=
      C.continuousAt (Iio_mem_nhds N)
    exact E.mono fun _ H=>H.le
  have C : ContinuousAt (fun z=> (localBranchArg z).val) 0 := by
    apply branchPair_continuous.continuousAt.congr_of_eventuallyEq
    filter_upwards [F] with z H
    simp [localBranchArg,H]
  exact tendsto_subtype_rng.mpr C.tendsto

def localActualCapPoint (v : Bool×Bool) (z : ℂ) : FourCoreScreen :=
  ((actual_four_core_screen_chart v.1 v.2).symm (localBranchArg z)).val

private theorem localActualCapPoint_zero (v : Bool×Bool) :
    localActualCapPoint v 0=actualCoreCentre v := by
  have E : localBranchArg 0=(⟨(0,0),by norm_num [cornerNormSq]⟩ : CornerDisc 4) := by
    apply Subtype.ext
    simp [localBranchArg,branchPair,cornerNormSq]
  unfold localActualCapPoint actualCoreCentre
  rw [E]

private theorem localActualCapPoint_tendsto (v : Bool×Bool) :
    Tendsto (localActualCapPoint v) (𝓝 (0:ℂ)) (𝓝 (actualCoreCentre v)) := by
  have C : ContinuousAt (localActualCapPoint v) 0 :=
    continuous_subtypeVal.continuousAt.comp
      ((actual_four_core_screen_chart v.1 v.2).symm.continuous.continuousAt.comp
        localBranchArg_continuousAt)
  simpa only [localActualCapPoint_zero] using C.tendsto

/-- A global extension of the actual forcing germ in the old
unscaled isothermal coordinates at a flat cap centre. The radial
weight records the quiet conformal metric and is exactly one on
this germ. No statement is made about this extension outside it. -/
def actualAnnularCapFlatRHS (F : ℝ) (v w : Bool×Bool) (time : ℝ) (z : ℂ) : ℝ :=
  -(concreteAnnularPulse F v time (localActualCapPoint w z)-
    quietMean actualFourCoreQuietArea (concreteAnnularPulse F v time))/F *
      (capConformalWeight (cornerRad (branchPair z)))^2

theorem actual_annular_isothermal_forcing_constant_at_branch
    (F : ℝ) (v w : Bool×Bool) (t : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℂ), actualAnnularCapFlatRHS F v w t z=
      quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t)/F := by
  filter_upwards [(localActualCapPoint_tendsto w).eventually
    (actual_annular_pulse_constant_contrast_near_every_centre F v w t),
    branch_radius_lt_one_near_zero] with z Z R
  have E : concreteAnnularPulse F v t (localActualCapPoint w z) -
      quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t) =
      -quietMean actualFourCoreQuietArea (concreteAnnularPulse F v t) := Z
  unfold actualAnnularCapFlatRHS
  rw [actual_isothermal_cap_centre_unit_weight _ R.le,E,neg_neg,one_pow,mul_one]

/-- Once a C² even flat torus solve has been constructed, its germ at
each of the four real annular cap branch points gives a smooth physical
solution. The global flat solve and its geometric mean-zero lift are
not assumptions discharged by this local theorem. -/
theorem actual_annular_cap_branch_local_solution_from_flat
    (u : ℂ→ℝ) (F : ℝ) (v w : Bool×Bool) (t : ℝ)
    (U : ContDiffAt ℝ 2 u 0) (IE : ∀ᶠ z in 𝓝 (0:ℂ), u (-z)=u z)
    (UE : Δ u =ᶠ[𝓝 (0:ℂ)] pillowLiftDensity (actualAnnularCapFlatRHS F v w t)) :
    ∃ h : ℂ→ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h 0 ∧
      (Δ h =ᶠ[𝓝 (0:ℂ)] actualAnnularCapFlatRHS F v w t) ∧
      (u =ᶠ[𝓝 (0:ℂ)] h ∘ pillowSquare) :=
  pillowcase_local_poisson_descends_constant_germ u _ _ U IE UE
    (actual_annular_isothermal_forcing_constant_at_branch F v w t)

#print axioms actual_complex_square_is_old_corner_square
#print axioms actual_isothermal_weld_uses_scaled_complex_square
#print axioms actual_isothermal_cap_centre_unit_weight
#print axioms actual_annular_isothermal_forcing_constant_at_branch
#print axioms actual_annular_cap_branch_local_solution_from_flat
end
end SAQG.Full.Gravity.ProductScreen
