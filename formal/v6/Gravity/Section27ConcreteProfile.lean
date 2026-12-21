import Gravity.Section27Core
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Nonvacuous genuine smooth material preparation for the radial
construction. A normalized positive smooth bump is supported in the
literal annulus 1<ρ<3, away from the center. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace SAQG.Full.Gravity.ProductScreen

def concreteBump (ρ : ℝ) : ℝ :=
  Real.smoothTransition (ρ-1)*Real.smoothTransition (3-ρ)

theorem concreteBump_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) concreteBump := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem concreteBump_nonnegative (ρ : ℝ) : 0≤concreteBump ρ :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem concreteBump_mass_positive :
    0<coreArea concreteBump 3 := by
  apply intervalIntegral.integral_pos (by norm_num) concreteBump_smooth.continuous.continuousOn
  · exact fun x _ =>concreteBump_nonnegative x
  · refine ⟨2,by constructor <;> norm_num,?_⟩
    exact mul_pos (Real.smoothTransition.pos_of_pos (by norm_num)) (Real.smoothTransition.pos_of_pos (by norm_num))

def actualSmoothUnitCore : Profile where
  w := fun v=>concreteBump v/coreArea concreteBump 3
  smooth := concreteBump_smooth.continuous.div_const _
  nonneg := fun v=>div_nonneg (concreteBump_nonnegative v) concreteBump_mass_positive.le
  a := 1
  b := 3
  apos := by norm_num
  hab := by norm_num
  quiet_before := by
    intro v hv
    unfold concreteBump
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hv),zero_mul,zero_div]
  quiet_after := by
    intro v hv
    unfold concreteBump
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hv),mul_zero,zero_div]
  unit := by
    change (∫ v in (0:ℝ)..3,concreteBump v/coreArea concreteBump 3)=1
    rw [intervalIntegral.integral_div,←coreArea,div_self concreteBump_mass_positive.ne']

theorem actualSmoothUnitCore_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) actualSmoothUnitCore.w :=
  concreteBump_smooth.div_const _

#print axioms concreteBump_smooth
#print axioms concreteBump_mass_positive
#print axioms actualSmoothUnitCore
#print axioms actualSmoothUnitCore_smooth
end SAQG.Full.Gravity.ProductScreen
