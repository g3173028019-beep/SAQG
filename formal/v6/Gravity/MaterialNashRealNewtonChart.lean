import Gravity.MaterialNashNewtonChart

/-! Analytic interface for the original smooth problem. The grade domain
is a genuine additive subgroup of actual periodic fields, so estimates
never use a meaningless "tsum = 0" at a nonsmooth input. The hypotheses
are quantitative tame derivative/approximate inverse and remainder data,
not local surjectivity. -/
noncomputable section
open Finset Filter
open scoped Topology ContDiff ComplexConjugate
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def channelsReal {ι J : Type*} (x : TorusChannels ι J) : Prop :=
  ∀ j (z : Torus ι),conj (x j z)=x j z

def realRapidChannelsGroup (ι J : Type*) [Fintype ι] [DecidableEq ι] [Fintype J] :
    AddSubgroup (TorusChannels ι J) where
  carrier := {x : TorusChannels ι J | channelsRapid x ∧ channelsReal x}
  zero_mem' := ⟨fun _=>actual_torus_rapid_zero,by intro i z; simp⟩
  add_mem' := fun {a b} X Y=>⟨(original_channel_grade_add 0 0 _ _ X.1 Y.1).1,by
    intro i z
    change conj (a i z+b i z)=a i z+b i z
    rw [map_add,X.2 i z,Y.2 i z]⟩
  neg_mem' := fun {a} X=>⟨(original_channel_grade_neg 0 0 _ X.1).1,by
    intro i z
    change conj (-(a i z))= -(a i z)
    rw [map_neg,X.2 i z]⟩

abbrev RealRapidChannels (ι J : Type*) [Fintype ι] [DecidableEq ι] [Fintype J] :=
  ↥(realRapidChannelsGroup ι J)

variable {ι I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J]
local notation "X" => RealRapidChannels ι I
local notation "Y" => RealRapidChannels ι J

def RealRapidChannels.forget {A : Type*} [Fintype A] (x : RealRapidChannels ι A) :
    RapidChannels ι A := ⟨x.1,x.2.1⟩

def rrGrade {A : Type*} [Fintype A] (b k : ℕ) (x : RealRapidChannels ι A) :=
  channelGrade b k x.1

def rrProject {A : Type*} [Fintype A] (R : ℝ) (x : RealRapidChannels ι A) :
    RealRapidChannels ι A :=
  ⟨channelProject R x.1,
    original_channel_project_preserves_rapid R x.1 x.2.1,
    fun i z=>actual_torus_cutoff_preserves_real (x.1 i) (x.2.2 i) ⌊R-1⌋₊ z⟩

theorem rr_grade_nonneg {A : Type*} [Fintype A] (b k : ℕ) (x : RealRapidChannels ι A) :
    0≤rrGrade b k x := sr_grade_nonneg b k x.forget
theorem rr_grade_add {A : Type*} [Fintype A] (b k : ℕ) (x y : RealRapidChannels ι A) :
    rrGrade b k (x+y)≤rrGrade b k x+rrGrade b k y :=
  sr_grade_add b k x.forget y.forget
theorem rr_grade_neg {A : Type*} [Fintype A] (b k : ℕ) (x : RealRapidChannels ι A) :
    rrGrade b k (-x)=rrGrade b k x := sr_grade_neg b k x.forget
theorem rr_grade_zero {A : Type*} [Fintype A] (b k : ℕ) :
    rrGrade b k (0:RealRapidChannels ι A)=0 := sr_grade_zero b k
theorem rr_grade_sub {A : Type*} [Fintype A] (b k : ℕ) (x y : RealRapidChannels ι A) :
    rrGrade b k (x-y)≤rrGrade b k x+rrGrade b k y := sr_grade_sub b k x.forget y.forget
theorem rr_grade_mono {A : Type*} [Fintype A] (b : ℕ) {k l : ℕ} (H : k≤l)
    (x : RealRapidChannels ι A) : rrGrade b k x≤rrGrade b l x :=
  sr_grade_mono b H x.forget

theorem original_real_channel_series_preserves_reality {A : Type*} [Fintype A]
    (b : ℕ) (v : ℕ→RealRapidChannels ι A) (Q : Summable (fun n=>rrGrade b 0 (v n))) :
    channelsReal (fun j=>∑' n,(v n).1 j) := by
  intro j z
  have S : Summable (fun n=>‖(v n).1 j‖) :=
    Q.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>
      ((actual_torus_sup_le_grade_zero _ ((v n).2.1 j)).trans
        (torus_grade_mono 0 (b+0) (Nat.zero_le _) _ ((v n).2.1 j))).trans
        (original_channel_grade_controls_each b 0 (v n).1 j))
  have L := ((ContinuousMap.evalCLM ℝ z : C(Torus ι,ℂ)→L[ℝ]ℂ)).map_tsum S.of_norm
  change (∑' n,(v n).1 j) z = ∑' n,(v n).1 j z at L
  change conj ((∑' n,(v n).1 j) z)=(∑' n,(v n).1 j) z
  have Hc := ((RCLike.conjCLE (K:=ℂ)).toContinuousLinearMap).map_tsum
    (((ContinuousMap.evalCLM ℝ z : C(Torus ι,ℂ)→L[ℝ]ℂ)).summable S.of_norm)
  change conj (∑' n,(v n).1 j z)=∑' n,conj ((v n).1 j z) at Hc
  rw [L,Hc]
  exact tsum_congr (fun n=>(v n).2.2 j z)

-- The residual estimate is for this fixed prescribed target; quantifying
-- over unrelated targets would incorrectly require an exact off-shell inverse.
structure RealTargetedMaterialNewtonChart (ι I J : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype I] [Fintype J] (bₓ bᵧ d : ℕ) (r : ℝ) where
  target : RealRapidChannels ι J
  F : RealRapidChannels ι I→RealRapidChannels ι J
  differential : RealRapidChannels ι I→RealRapidChannels ι I→+RealRapidChannels ι J
  correction : RealRapidChannels ι I→RealRapidChannels ι J→RealRapidChannels ι I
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
  forward_tame : ∀ x,rrGrade bₓ 0 x<r → ∀ k,
    rrGrade bᵧ k (F x)≤valueConstant k*(1+rrGrade bₓ (k+d) x)
  correction_tame : ∀ x,rrGrade bₓ 0 x<r → ∀ y k,
    rrGrade bₓ k (correction x y)≤liftConstant k*
      (rrGrade bᵧ (k+d) y+rrGrade bₓ (k+d) x*rrGrade bᵧ d y)
  differential_low : ∀ x,rrGrade bₓ 0 x<r → ∀ h,
    rrGrade bᵧ 0 (differential x h)≤slopeConstant*rrGrade bₓ d h
  quadratic : ∀ x h,rrGrade bₓ 0 x<r → rrGrade bₓ 0 (x+h)<r →
    rrGrade bᵧ 0 (F (x+h)-F x-differential x h)≤remainderConstant*(rrGrade bₓ d h)^2
  approximateInverse : ∀ x,rrGrade bₓ 0 x<r → ∀ w,
    rrGrade bᵧ 0 (differential x (correction x w)-w)≤
      residualConstant*rrGrade bᵧ d (target-F x)*rrGrade bᵧ d w
  localReadback : ∀ x z,rrGrade bₓ 0 x<r → rrGrade bₓ 0 z<r →
    rrGrade bᵧ 0 (F x-F z)≤readbackConstant*rrGrade bₓ d (x-z)

namespace RealTargetedMaterialNewtonChart
variable {bₓ bᵧ d : ℕ} {r : ℝ}

def error (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (x : X) : ℝ :=
  rrGrade bᵧ 0 (N.target-N.F x)

def move (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (T : ℝ) (x : X) : X :=
  rrProject (T^6) (N.correction x (rrProject (T^5) (N.target-N.F x)))

def forwardConstant (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (k : ℕ) : ℝ :=
  rrGrade bᵧ k N.target+2*N.valueConstant k

def quadraticConstant (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r) : ℝ :=
  4*N.remainderConstant*(N.liftConstant 0)^2+N.residualConstant

def tailConstant (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r) (b : ℕ) : ℝ :=
  let m := b+15*d
  N.forwardConstant m+N.slopeConstant*(2*N.liftConstant (d+m))+
    N.residualConstant*N.forwardConstant (d+m)

theorem original_tame_actual_correction_bound (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r)
    (T : ℝ) (T₁ : 1≤T) (x : X) (H : rrGrade bₓ 0 x<r)
    (high : rrGrade bₓ d x≤T^(4*d)) (k : ℕ) :
    rrGrade bₓ k (N.move T x)≤2*N.liftConstant 0*T^(6*k+10*d)*N.error x := by
  let u := rrProject (T^5) (N.target-N.F x)
  let w := N.correction x u
  let e := N.error x
  have U : rrGrade bᵧ d u≤T^(5*d)*e := by
    simpa only [rrGrade,rrProject,u,error,e,Nat.zero_add,pow_mul] using
      original_channel_project_gain (T^5) (one_le_pow₀ T₁) (N.target-N.F x).1 (N.target-N.F x).2.1 bᵧ 0 d
  have K : 0≤N.liftConstant 0 := N.lift_nonneg _
  have T₀ : 0≤T := zero_le_one.trans T₁
  have V : rrGrade bₓ 0 w≤2*N.liftConstant 0*T^(10*d)*e := by
    have W := N.correction_tame x H u 0
    simp only [Nat.zero_add] at W
    calc
      _ ≤ N.liftConstant 0*(rrGrade bᵧ d u+rrGrade bₓ d x*rrGrade bᵧ d u) := W
      _ ≤ N.liftConstant 0*(T^(5*d)*e+T^(4*d)*(T^(5*d)*e)) :=
        mul_le_mul_of_nonneg_left (add_le_add U
          (mul_le_mul high U (rr_grade_nonneg _ _ _) (pow_nonneg T₀ _))) K
      _ = N.liftConstant 0*(T^(5*d)*e+T^(4*d+5*d)*e) := by rw [pow_add,mul_assoc]
      _ ≤ N.liftConstant 0*(T^(10*d)*e+T^(10*d)*e) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T₁ (by omega)) (rr_grade_nonneg _ _ _))
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T₁ (by omega)) (rr_grade_nonneg _ _ _))) K
      _ = _ := by ring
  have S : rrGrade bₓ k (N.move T x)≤T^(6*k)*rrGrade bₓ 0 w := by
    simpa only [rrGrade,rrProject,move,u,w,Nat.zero_add,pow_mul] using
      original_channel_project_gain (T^6) (one_le_pow₀ T₁) w.1 w.2.1 bₓ 0 k
  exact S.trans (by
    have P := mul_le_mul_of_nonneg_left V (pow_nonneg T₀ (6*k))
    rwa [show T^(6*k)*(2*N.liftConstant 0*T^(10*d)*e)=
      2*N.liftConstant 0*T^(6*k+10*d)*e by rw [pow_add]; ring] at P)

theorem original_actual_three_scale_residual (N : RealTargetedMaterialNewtonChart ι I J bₓ bᵧ d r)
    (T : ℝ) (T₁ : 1≤T) (x : X) (H : rrGrade bₓ 0 x<r)
    (Next : rrGrade bₓ 0 (x+N.move T x)<r) (E : N.error x≤1)
    (high : ∀ k,rrGrade bₓ k x≤T^(4*k)) :
    ∀ b : ℕ,N.error (x+N.move T x)≤
      N.quadraticConstant*T^(32*d)*(N.error x)^2+N.tailConstant b/T^b := by
  let residual := N.target-N.F x
  let u := rrProject (T^5) residual
  let w := N.correction x u
  let dx := rrProject (T^6) w
  have T₀ : 0≤T := zero_le_one.trans T₁
  have Rh (k : ℕ) : rrGrade bᵧ k residual≤N.forwardConstant k*T^(4*(k+d)) := by
    have B : 1≤T^(4*(k+d)) := one_le_pow₀ T₁
    calc
      _ ≤ rrGrade bᵧ k N.target+rrGrade bᵧ k (N.F x) := rr_grade_sub _ _ _ _
      _ ≤ rrGrade bᵧ k N.target+N.valueConstant k*(1+rrGrade bₓ (k+d) x) :=
        add_le_add le_rfl (N.forward_tame x H k)
      _ ≤ rrGrade bᵧ k N.target*T^(4*(k+d))+
          N.valueConstant k*(T^(4*(k+d))+T^(4*(k+d))) := by
        exact add_le_add (le_mul_of_one_le_right (rr_grade_nonneg _ _ _) B)
          (mul_le_mul_of_nonneg_left (add_le_add B (high _)) (N.value_nonneg _))
      _ = _ := by unfold forwardConstant; ring
  have UG (k : ℕ) : rrGrade bᵧ k u≤(T^5)^k*rrGrade bᵧ 0 residual := by
    simpa only [rrGrade,rrProject,Nat.zero_add,u] using
      original_channel_project_gain (T^5) (one_le_pow₀ T₁) residual.1 residual.2.1 bᵧ 0 k
  have UT (k m : ℕ) : rrGrade bᵧ k (residual-u)≤rrGrade bᵧ (k+m) residual/(T^5)^m :=
    original_channel_project_tail (T^5) (one_le_pow₀ T₁) residual.1 residual.2.1 bᵧ k m
  have WG (k : ℕ) : rrGrade bₓ k dx≤(T^6)^k*rrGrade bₓ 0 w := by
    simpa only [rrGrade,rrProject,Nat.zero_add,dx] using
      original_channel_project_gain (T^6) (one_le_pow₀ T₁) w.1 w.2.1 bₓ 0 k
  have WT (k m : ℕ) : rrGrade bₓ k (w-dx)≤rrGrade bₓ (k+m) w/(T^6)^m :=
    original_channel_project_tail (T^6) (one_le_pow₀ T₁) w.1 w.2.1 bₓ k m
  obtain ⟨_,R⟩ := three_scale_newton_one_step (E:=X) («Y»:=Y) (rrGrade bₓ) (rrGrade bᵧ)
    (rr_grade_nonneg bₓ) (rr_grade_nonneg bᵧ) (rr_grade_add bᵧ) (rr_grade_neg bᵧ)
    N.F (N.differential x) x w dx N.target u T T₁ d N.liftConstant N.forwardConstant
    N.slopeConstant N.remainderConstant N.residualConstant N.lift_nonneg
    (fun k=>add_nonneg (rr_grade_nonneg _ _ _) (mul_nonneg zero_le_two (N.value_nonneg _)))
    N.slope_nonneg N.remainder_nonneg N.residual_nonneg E high Rh UG UT
    (N.correction_tame x H u) WG WT (N.differential_low x H)
    (N.quadratic x dx H Next) (N.approximateInverse x H u)
  exact R

#print axioms SAQG.Sections.Gravity.MaterialNash.rr_grade_mono
#print axioms SAQG.Sections.Gravity.MaterialNash.original_real_channel_series_preserves_reality
#print axioms original_actual_three_scale_residual
#print axioms original_tame_actual_correction_bound
end RealTargetedMaterialNewtonChart
end SAQG.Sections.Gravity.MaterialNash
