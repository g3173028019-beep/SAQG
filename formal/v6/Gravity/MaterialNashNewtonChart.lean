import Gravity.MaterialNashNewtonTuple
import Gravity.MaterialNashNewtonBall
import Gravity.MaterialNashNewtonStep

/-! Analytic interface for the original smooth problem. The grade domain
is a genuine additive subgroup of actual periodic fields, so estimates
never use a meaningless "tsum = 0" at a nonsmooth input. The hypotheses
are quantitative tame derivative/approximate inverse and remainder data,
not local surjectivity. -/
noncomputable section
open Finset Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def rapidChannelsGroup (ι J : Type*) [Fintype ι] [DecidableEq ι] [Fintype J] :
    AddSubgroup (TorusChannels ι J) where
  carrier := {x : TorusChannels ι J | channelsRapid x}
  zero_mem' := fun _=>actual_torus_rapid_zero
  add_mem' := fun X Y=>(original_channel_grade_add 0 0 _ _ X Y).1
  neg_mem' := fun X=>(original_channel_grade_neg 0 0 _ X).1

abbrev RapidChannels (ι J : Type*) [Fintype ι] [DecidableEq ι] [Fintype J] :=
  ↥(rapidChannelsGroup ι J)

variable {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
local notation "X" => RapidChannels ι I
local notation "Y" => RapidChannels ι J

def srGrade {A : Type*} [Fintype A] (b k : ℕ) (x : RapidChannels ι A) := channelGrade b k x.1
def srProject {A : Type*} [Fintype A] (R : ℝ) (x : RapidChannels ι A) :
    RapidChannels ι A := ⟨channelProject R x.1,original_channel_project_preserves_rapid R x.1 x.2⟩

theorem sr_grade_nonneg {A : Type*} [Fintype A] (b k : ℕ) (x : RapidChannels ι A) :
    0≤srGrade b k x := original_channel_grade_nonneg b k x.1
theorem sr_grade_add {A : Type*} [Fintype A] (b k : ℕ) (x y : RapidChannels ι A) :
    srGrade b k (x+y)≤srGrade b k x+srGrade b k y :=
  (original_channel_grade_add b k x.1 y.1 x.2 y.2).2
theorem sr_grade_neg {A : Type*} [Fintype A] (b k : ℕ) (x : RapidChannels ι A) :
    srGrade b k (-x)=srGrade b k x := (original_channel_grade_neg b k x.1 x.2).2
theorem sr_grade_zero {A : Type*} [Fintype A] (b k : ℕ) :
    srGrade b k (0:RapidChannels ι A)=0 := original_channel_grade_zero b k
theorem sr_grade_sub {A : Type*} [Fintype A] (b k : ℕ) (x y : RapidChannels ι A) :
    srGrade b k (x-y)≤srGrade b k x+srGrade b k y := by
  simpa only [sub_eq_add_neg,sr_grade_neg] using sr_grade_add b k x (-y)
theorem sr_grade_mono {A : Type*} [Fintype A] (b : ℕ) {k l : ℕ} (H : k≤l)
    (x : RapidChannels ι A) : srGrade b k x≤srGrade b l x := by
  unfold srGrade channelGrade
  exact Finset.sum_le_sum fun i _=>torus_grade_mono _ _ (Nat.add_le_add_left H b) (x.1 i) (x.2 i)

-- The residual estimate is for this fixed prescribed target; quantifying
-- over unrelated targets would incorrectly require an exact off-shell inverse.
structure TargetedMaterialNewtonChart (ι I J : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype J] (bₓ bᵧ d : ℕ) (r : ℝ) where
  target : RapidChannels ι J
  F : RapidChannels ι I→RapidChannels ι J
  differential : RapidChannels ι I→RapidChannels ι I→+RapidChannels ι J
  correction : RapidChannels ι I→RapidChannels ι J→RapidChannels ι I
  valueConstant : ℕ→ℝ
  liftConstant : ℕ→ℝ
  slopeConstant : ℝ
  remainderConstant : ℝ
  residualConstant : ℝ
  readbackConstant : ℝ
  value_nonneg : ∀ k,0≤valueConstant k
  lift_nonneg : ∀ k,0≤liftConstant k
  slope_nonneg : 0≤slopeConstant
  remainder_nonneg : 0≤remainderConstant
  residual_nonneg : 0≤residualConstant
  readback_nonneg : 0≤readbackConstant
  at_origin : F 0=0
  forward_tame : ∀ x,srGrade bₓ 0 x<r → ∀ k,
    srGrade bᵧ k (F x)≤valueConstant k*(1+srGrade bₓ (k+d) x)
  correction_tame : ∀ x,srGrade bₓ 0 x<r → ∀ y k,
    srGrade bₓ k (correction x y)≤liftConstant k*
      (srGrade bᵧ (k+d) y+srGrade bₓ (k+d) x*srGrade bᵧ d y)
  differential_low : ∀ x,srGrade bₓ 0 x<r → ∀ h,
    srGrade bᵧ 0 (differential x h)≤slopeConstant*srGrade bₓ d h
  quadratic : ∀ x h,srGrade bₓ 0 x<r → srGrade bₓ 0 (x+h)<r →
    srGrade bᵧ 0 (F (x+h)-F x-differential x h)≤remainderConstant*(srGrade bₓ d h)^2
  approximateInverse : ∀ x,srGrade bₓ 0 x<r → ∀ w,
    srGrade bᵧ 0 (differential x (correction x w)-w)≤
      residualConstant*srGrade bᵧ d (target-F x)*srGrade bᵧ d w
  localReadback : ∀ x z,srGrade bₓ 0 x<r → srGrade bₓ 0 z<r →
    srGrade bᵧ 0 (F x-F z)≤readbackConstant*srGrade bₓ d (x-z)

namespace TargetedMaterialNewtonChart
variable {bₓ bᵧ d : ℕ} {r : ℝ}

def error (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (x : X) : ℝ :=
  srGrade bᵧ 0 (N.target-N.F x)

def move (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (T : ℝ) (x : X) : X :=
  srProject (T^6) (N.correction x (srProject (T^5) (N.target-N.F x)))

def forwardConstant (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (k : ℕ) : ℝ :=
  srGrade bᵧ k N.target+2*N.valueConstant k

def quadraticConstant (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r) : ℝ :=
  4*N.remainderConstant*(N.liftConstant 0)^2+N.residualConstant

def tailConstant (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (b : ℕ) : ℝ :=
  let m := b+15*d
  N.forwardConstant m+N.slopeConstant*(2*N.liftConstant (d+m))+
    N.residualConstant*N.forwardConstant (d+m)

theorem original_tame_actual_correction_bound (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r)
    (T : ℝ) (T₁ : 1≤T) (x : X) (H : srGrade bₓ 0 x<r)
    (high : srGrade bₓ d x≤T^(4*d)) (k : ℕ) :
    srGrade bₓ k (N.move T x)≤2*N.liftConstant 0*T^(6*k+10*d)*N.error x := by
  let u := srProject (T^5) (N.target-N.F x)
  let w := N.correction x u
  let e := N.error x
  have U : srGrade bᵧ d u≤T^(5*d)*e := by
    simpa only [srGrade,srProject,u,error,e,Nat.zero_add,pow_mul] using
      original_channel_project_gain (T^5) (one_le_pow₀ T₁) (N.target-N.F x).1 (N.target-N.F x).2 bᵧ 0 d
  have K : 0≤N.liftConstant 0 := N.lift_nonneg _
  have T₀ : 0≤T := zero_le_one.trans T₁
  have V : srGrade bₓ 0 w≤2*N.liftConstant 0*T^(10*d)*e := by
    have W := N.correction_tame x H u 0
    simp only [Nat.zero_add] at W
    calc
      _ ≤ N.liftConstant 0*(srGrade bᵧ d u+srGrade bₓ d x*srGrade bᵧ d u) := W
      _ ≤ N.liftConstant 0*(T^(5*d)*e+T^(4*d)*(T^(5*d)*e)) :=
        mul_le_mul_of_nonneg_left (add_le_add U
          (mul_le_mul high U (sr_grade_nonneg _ _ _) (pow_nonneg T₀ _))) K
      _ = N.liftConstant 0*(T^(5*d)*e+T^(4*d+5*d)*e) := by rw [pow_add,mul_assoc]
      _ ≤ N.liftConstant 0*(T^(10*d)*e+T^(10*d)*e) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T₁ (by omega)) (sr_grade_nonneg _ _ _))
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T₁ (by omega)) (sr_grade_nonneg _ _ _))) K
      _ = _ := by ring
  have S : srGrade bₓ k (N.move T x)≤T^(6*k)*srGrade bₓ 0 w := by
    simpa only [srGrade,srProject,move,u,w,Nat.zero_add,pow_mul] using
      original_channel_project_gain (T^6) (one_le_pow₀ T₁) w.1 w.2 bₓ 0 k
  exact S.trans (by
    have P := mul_le_mul_of_nonneg_left V (pow_nonneg T₀ (6*k))
    rwa [show T^(6*k)*(2*N.liftConstant 0*T^(10*d)*e)=
      2*N.liftConstant 0*T^(6*k+10*d)*e by rw [pow_add]; ring] at P)

theorem original_actual_three_scale_residual (N : TargetedMaterialNewtonChart ι I J bₓ bᵧ d r)
    (T : ℝ) (T₁ : 1≤T) (x : X) (H : srGrade bₓ 0 x<r)
    (Next : srGrade bₓ 0 (x+N.move T x)<r) (E : N.error x≤1)
    (high : ∀ k,srGrade bₓ k x≤T^(4*k)) :
    ∀ b : ℕ,N.error (x+N.move T x)≤
      N.quadraticConstant*T^(32*d)*(N.error x)^2+N.tailConstant b/T^b := by
  let residual := N.target-N.F x
  let u := srProject (T^5) residual
  let w := N.correction x u
  let dx := srProject (T^6) w
  have T₀ : 0≤T := zero_le_one.trans T₁
  have Rh (k : ℕ) : srGrade bᵧ k residual≤N.forwardConstant k*T^(4*(k+d)) := by
    have B : 1≤T^(4*(k+d)) := one_le_pow₀ T₁
    calc
      _ ≤ srGrade bᵧ k N.target+srGrade bᵧ k (N.F x) := sr_grade_sub _ _ _ _
      _ ≤ srGrade bᵧ k N.target+N.valueConstant k*(1+srGrade bₓ (k+d) x) :=
        add_le_add le_rfl (N.forward_tame x H k)
      _ ≤ srGrade bᵧ k N.target*T^(4*(k+d))+
          N.valueConstant k*(T^(4*(k+d))+T^(4*(k+d))) := by
        exact add_le_add (le_mul_of_one_le_right (sr_grade_nonneg _ _ _) B)
          (mul_le_mul_of_nonneg_left (add_le_add B (high _)) (N.value_nonneg _))
      _ = _ := by unfold forwardConstant; ring
  have UG (k : ℕ) : srGrade bᵧ k u≤(T^5)^k*srGrade bᵧ 0 residual := by
    simpa only [srGrade,srProject,Nat.zero_add,u] using
      original_channel_project_gain (T^5) (one_le_pow₀ T₁) residual.1 residual.2 bᵧ 0 k
  have UT (k m : ℕ) : srGrade bᵧ k (residual-u)≤srGrade bᵧ (k+m) residual/(T^5)^m :=
    original_channel_project_tail (T^5) (one_le_pow₀ T₁) residual.1 residual.2 bᵧ k m
  have WG (k : ℕ) : srGrade bₓ k dx≤(T^6)^k*srGrade bₓ 0 w := by
    simpa only [srGrade,srProject,Nat.zero_add,dx] using
      original_channel_project_gain (T^6) (one_le_pow₀ T₁) w.1 w.2 bₓ 0 k
  have WT (k m : ℕ) : srGrade bₓ k (w-dx)≤srGrade bₓ (k+m) w/(T^6)^m :=
    original_channel_project_tail (T^6) (one_le_pow₀ T₁) w.1 w.2 bₓ k m
  obtain ⟨_,R⟩ := three_scale_newton_one_step (E:=X) («Y»:=Y) (srGrade bₓ) (srGrade bᵧ)
    (sr_grade_nonneg bₓ) (sr_grade_nonneg bᵧ) (sr_grade_add bᵧ) (sr_grade_neg bᵧ)
    N.F (N.differential x) x w dx N.target u T T₁ d N.liftConstant N.forwardConstant
    N.slopeConstant N.remainderConstant N.residualConstant N.lift_nonneg
    (fun k=>add_nonneg (sr_grade_nonneg _ _ _) (mul_nonneg zero_le_two (N.value_nonneg _)))
    N.slope_nonneg N.remainder_nonneg N.residual_nonneg E high Rh UG UT
    (N.correction_tame x H u) WG WT (N.differential_low x H)
    (N.quadratic x dx H Next) (N.approximateInverse x H u)
  exact R

#print axioms SAQG.Sections.Gravity.MaterialNash.sr_grade_mono
#print axioms original_actual_three_scale_residual
#print axioms original_tame_actual_correction_bound
end TargetedMaterialNewtonChart
end SAQG.Sections.Gravity.MaterialNash
