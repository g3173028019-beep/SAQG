import Gravity.CollisionTrajectory
import Gravity.CollisionExperiment
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Last finite trajectory and wake readbacks of §28. Measured material
marks retain their own factors. The strict quadratic correction belongs
only to independent affine beacons. -/
namespace SAQG.Sections.Gravity.Collision
open Set MeasureTheory Filter Asymptotics
open scoped Interval Topology Asymptotics
noncomputable section

def CutRectangle.window (R : CutRectangle) : Set (ℝ×ℝ) :=
  Ioc R.u0 R.u1 ×ˢ Ioc R.v0 R.v1

theorem actual_rect_product_measure_readout (R : CutRectangle) (J : ℝ→ℝ→ℝ)
    (I : IntegrableOn (fun x : ℝ×ℝ=>J x.1 x.2) R.window) :
    R.integrate J=∫ x in R.window,J x.1 x.2 := by
  have V : (volume : Measure (ℝ×ℝ))=(volume : Measure ℝ).prod volume := rfl
  unfold CutRectangle.window IntegrableOn at I
  rw [V,←Measure.prod_restrict] at I
  unfold CutRectangle.integrate CutRectangle.window
  rw [V,←Measure.prod_restrict,integral_prod _ I]
  simp only [intervalIntegral.integral_of_le R.u_nonempty,
    intervalIntegral.integral_of_le R.v_nonempty]

theorem actual_clock_memory_loaded_trajectory_image {G R} (H : HeldCollision G R)
    (Ω : Set (ℝ×ℝ)) (f : (ℝ×ℝ)→ℝ×ℝ) (T : (ℝ×ℝ)→LoadedChartJet)
    (I : IntegrableOn (fun x : ℝ×ℝ=>H.J x.1 x.2) R.window)
    (S : MeasurableSet Ω) (F : InjOn f Ω)
    (D : ∀ x∈Ω,HasFDerivWithinAt f (T x).differential Ω x)
    (Y : f '' Ω⊆R.window)
    (Outside : ∀ x∈R.window \ (f '' Ω),H.J x.1 x.2=0)
    (J : ∀ x∈Ω,H.J (f x).1 (f x).2=(T x).point.Juv)
    (M : ∀ x∈Ω,(T x).N=H.N) :
    let ΔX := G.X (H.shared.r R.u1 R.v1)-G.X (H.split.r R.u1 R.v1)
    ΔX=H.N*(∫ x in Ω,(T x).a*((T x).uη/(T x).uξ)) ∧
      ΔX=H.N*(∫ x in Ω,(T x).b*((T x).vξ/(T x).vη)) := by
  intro ΔX
  obtain ⟨P,Q⟩ := actual_loaded_flux_change_variables Ω f (fun x=>H.J x.1 x.2) T H.N S F D J M
  have K : ΔX=∫ x in R.window,H.J x.1 x.2/2 := by
    change G.X (H.shared.r R.u1 R.v1)-G.X (H.split.r R.u1 R.v1)=_
    rw [(original_same_empty_weight_collision H).1,actual_rect_product_measure_readout _ _ I,integral_div]
  have Z := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ:=volume)
    (f:=fun x : ℝ×ℝ=>H.J x.1 x.2/2)
    (measurableSet_Ioc.prod measurableSet_Ioc) Y (fun x X=>by rw [Outside x X,zero_div])
  exact ⟨K.trans (Z.trans P),K.trans (Z.trans Q)⟩

theorem actual_einstein_finite_deficit_second_order :
    (fun d : ℝ=>(d-1+Real.exp (-d))/2-d^2/4) =o[𝓝 0] (fun d=>d^2) := by
  have L : Tendsto (fun d : ℝ=> -d) (𝓝 0) (𝓝 0) :=
    (continuous_neg : Continuous (fun d : ℝ=> -d)).tendsto' 0 0 (by simp)
  have H := ((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto L).const_mul_left (1/2:ℝ)
  convert H using 1
  · funext d
    simp only [Function.comp_apply]
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
    ring
  · funext d
    simp

/-- Once both pulses have passed a cut, extending a cut through a zero
mixed-stress strip cannot alter the exact charge memory. This does not
assume that either area ratio stops contracting. -/
theorem actual_late_memory_constant_vertical_extension (R : CutRectangle)
    (b : ℝ) (B : R.v1≤b) (J : ℝ→ℝ→ℝ)
    (I : ∀ u∈Icc R.u0 R.u1,IntervalIntegrable (J u) volume R.v0 R.v1)
    (Z : ∀ u∈Icc R.u0 R.u1,∀ v∈Icc R.v1 b,J u v=0) :
    (⟨R.u0,R.u1,R.v0,b,R.u_nonempty,R.v_nonempty.trans B⟩ : CutRectangle).integrate J=
      R.integrate J := by
  unfold CutRectangle.integrate
  apply intervalIntegral.integral_congr
  intro u U
  rw [uIcc_of_le R.u_nonempty] at U
  have E : (fun v=>J u v)=ᵐ[volume.restrict (Ι R.v1 b)] fun _=>0 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_uIoc : MeasurableSet (Ι R.v1 b))] with v V
    exact Z u U v (by simpa only [uIcc_of_le B] using (uIoc_subset_uIcc V))
  have IQ : IntervalIntegrable (J u) volume R.v1 b := by
    apply (intervalIntegrable_congr_ae E).2
    exact intervalIntegrable_const
  have Q : (∫ v in R.v1..b,J u v)=0 := by
    rw [intervalIntegral.integral_congr_ae_restrict E,intervalIntegral.integral_zero]
  have M := intervalIntegral.integral_add_adjacent_intervals (I u U) IQ
  rw [Q,add_zero] at M
  exact M.symm

/-- In the actual separated loaded coordinates the ξ and η profile
strengths depend only on their own pulse labels. Fubini gives the printed
two *nested* measured-trajectory integrals from the established 2D COV. -/
theorem actual_loaded_trajectory_nested_profiles (C : CutRectangle)
    (T : (ℝ×ℝ)→LoadedChartJet) (f' g' : ℝ→ℝ)
    (F : ∀ x∈C.window,(T x).fξ=f' x.1)
    (G : ∀ x∈C.window,(T x).gη=g' x.2)
    (ID : IntegrableOn (fun x : ℝ×ℝ=>(f' x.1)^2/2*((T x).uη/(T x).uξ)) C.window)
    (IU : IntegrableOn (fun x : ℝ×ℝ=>(g' x.2)^2/2*((T x).vξ/(T x).vη)) C.window) :
    (∫ x in C.window,(T x).a*((T x).uη/(T x).uξ))=
      (∫ ξ in C.u0..C.u1,(f' ξ)^2/2*(∫ η in C.v0..C.v1,(T (ξ,η)).uη/(T (ξ,η)).uξ)) ∧
    (∫ x in C.window,(T x).b*((T x).vξ/(T x).vη))=
      (∫ η in C.v0..C.v1,(g' η)^2/2*(∫ ξ in C.u0..C.u1,(T (ξ,η)).vξ/(T (ξ,η)).vη)) := by
  have V : (volume : Measure (ℝ×ℝ))=(volume : Measure ℝ).prod volume := rfl
  have S : MeasurableSet C.window := measurableSet_Ioc.prod measurableSet_Ioc
  have α : ∀ x∈C.window,(T x).a=(f' x.1)^2/2 := by
    intro x X
    exact congrArg (fun y : ℝ=>y^2/2) (F x X)
  have β : ∀ x∈C.window,(T x).b=(g' x.2)^2/2 := by
    intro x X
    exact congrArg (fun y : ℝ=>y^2/2) (G x X)
  unfold IntegrableOn CutRectangle.window at ID IU
  rw [V,←Measure.prod_restrict] at ID IU
  constructor
  · calc
      _ = ∫ x in C.window,(f' x.1)^2/2*((T x).uη/(T x).uξ) :=
        setIntegral_congr_fun S (fun x X=>
          congrArg (fun a=>a*((T x).uη/(T x).uξ)) (α x X))
      _ = _ := by
        unfold CutRectangle.window
        rw [V,←Measure.prod_restrict,integral_prod _ ID]
        simp only [intervalIntegral.integral_of_le C.u_nonempty,
          intervalIntegral.integral_of_le C.v_nonempty,integral_const_mul]
  · calc
      _ = ∫ x in C.window,(g' x.2)^2/2*((T x).vξ/(T x).vη) :=
        setIntegral_congr_fun S (fun x X=>
          congrArg (fun b=>b*((T x).vξ/(T x).vη)) (β x X))
      _ = _ := by
        unfold CutRectangle.window
        rw [V,←Measure.prod_restrict,integral_prod_symm _ IU]
        simp only [intervalIntegral.integral_of_le C.u_nonempty,
          intervalIntegral.integral_of_le C.v_nonempty,integral_const_mul]

def cumulativePulseStrength (f' : ℝ→ℝ) (t : ℝ) : ℝ := ∫ s in Iic t,(f' s)^2/2

/-- A compactly supported pulse has its actual total integrated strength
once the last mark has passed. This is A(∞) or B(∞), without a fitted width. -/
theorem actual_late_pulse_total (f' : ℝ→ℝ) (t : ℝ) (E : ∀ s>t,f' s=0) :
    cumulativePulseStrength f' t=∫ s,(f' s)^2/2 := by
  unfold cumulativePulseStrength
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s S
  have P : t<s := lt_of_not_ge S
  simp [E s P]

private theorem physical_clock_interval_density (G : ClockLaw) (a b : ℝ)
    (A : 0<a) (AB : a≤b) :
    (∫ x in a..b,clockWeight G.Z G.Xp x*G.Xp x)=
      clockPrimitive G.Z G.Xp b-clockPrimitive G.Z G.Xp a := by
  have CX : ContinuousOn G.Xp (Ioi 0) := fun x X=>(G.dxp x X).continuousAt.continuousWithinAt
  have CZ : ContinuousOn G.Z (Ioi 0) := fun x X=>(G.dz x X).continuousAt.continuousWithinAt
  have D (x : ℝ) (X : x∈[[a,b]]) : 0<x := by
    rw [uIcc_of_le AB] at X
    exact A.trans_le X.1
  have C : ContinuousOn (fun x=>G.Z x/G.Xp x) (Ioi 0) :=
    CZ.div CX (fun x X=>(G.xp_pos x X).ne')
  calc
    _ = ∫ x in a..b,G.Z x/G.Xp x := by
      refine intervalIntegral.integral_congr fun x U=>?_
      unfold clockWeight
      field_simp [(G.xp_pos x (D x U)).ne']
    _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x U=>actual_clock_primitive_derivative G.Z G.Xp CZ CX G.xp_pos x (D x U))
      ((C.mono D).intervalIntegrable)

theorem actual_original_collision_charge_coordinate_clock {G R} (H : HeldCollision G R)
    (invX : ℝ→ℝ) (AB : H.split.r R.u1 R.v1≤H.shared.r R.u1 R.v1)
    (LI : ∀ x∈Icc (H.split.r R.u1 R.v1) (H.shared.r R.u1 R.v1),invX (G.X x)=x)
    (WI : ContinuousOn (clockWeight G.Z G.Xp∘invX)
      (Icc (G.X (H.split.r R.u1 R.v1)) (G.X (H.shared.r R.u1 R.v1)))) :
    beaconComparison R H.shared.σ H.split.σ =
      (∫ x in G.X (H.split.r R.u1 R.v1)..G.X (H.shared.r R.u1 R.v1),
        clockWeight G.Z G.Xp (invX x))+
      R.integrate (fun u v=>clockWeight G.Z G.Xp (H.shared.r u v)*H.J u v)/2 := by
  let a := H.split.r R.u1 R.v1
  let b := H.shared.r R.u1 R.v1
  have A : 0<a := H.splitPos.area R.u1 ⟨R.u_nonempty,le_rfl⟩ R.v1 ⟨R.v_nonempty,le_rfl⟩
  have M : StrictMonoOn G.X (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun r R=>(G.dx r R).continuousAt.continuousWithinAt
    · intro r R
      have K : 0<r := interior_subset R
      rw [(G.dx r K).deriv]
      exact G.xp_pos r K
  have XP (x : ℝ) (X : x∈Icc a b) : 0<x := A.trans_le X.1
  have K := actual_endpoint_change_to_charge G.X G.Xp (clockWeight G.Z G.Xp) invX a b AB
    (fun x X=>G.dx x (XP x X)) LI
    (fun x X=>(G.dxp x (XP x X)).continuousAt.continuousWithinAt)
    (M.monotoneOn.mono XP) WI
  rw [(original_same_empty_weight_collision H).2]
  rw [←physical_clock_interval_density G a b A AB,K]

theorem actual_einstein_clock_primitive (F r : ℝ) (F0 : 0<F) (R : 0<r) :
    clockPrimitive (fun s=>F/(2*s)) (fun _=>F) r=Real.log r/2 := by
  unfold clockPrimitive
  have D (x : ℝ) (X : x∈[[(1:ℝ),r]]) : 0<x := (lt_min (by norm_num) R).trans_le X.1
  have W : ContinuousOn (fun x : ℝ=>1/(2*x)) [[(1:ℝ),r]] :=
    continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
      (fun x X=>mul_ne_zero (by exact two_ne_zero) (D x X).ne')
  calc
    _ = ∫ x in (1:ℝ)..r,1/(2*x) := by
      refine intervalIntegral.integral_congr fun x X=>?_
      field_simp [(D x X).ne',F0.ne']
    _ = _ := by
      have E (x : ℝ) (X : x∈[[(1:ℝ),r]]) :
          HasDerivAt (fun x=>Real.log x/2) (1/(2*x)) x := by
        have L := (Real.hasDerivAt_log (D x X).ne').div_const 2
        convert L using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt E W.intervalIntegrable,Real.log_one,zero_div,sub_zero]

/-- Literal finite Einstein expression for the same joined physical experiment,
with Z=F/(2r) in the genuine held normal plane. -/
theorem original_einstein_finite_readout {G R} (H : HeldCollision G R) (F : ℝ) (F0 : 0<F)
    (X : G.X=fun r=>F*r) (Xp : G.Xp=fun _=>F) (Z : G.Z=fun r=>F/(2*r)) :
    beaconComparison R H.shared.σ H.split.σ =
      Real.log (H.shared.r R.u1 R.v1/H.split.r R.u1 R.v1)/2+
        R.integrate (fun u v=>H.J u v/H.shared.r u v)/(4*F) ∧
    F*(H.shared.r R.u1 R.v1-H.split.r R.u1 R.v1)=R.integrate H.J/2 := by
  have HM := (original_same_empty_weight_collision H).1
  rw [X] at HM
  refine ⟨?_,by simpa only [mul_sub] using HM⟩
  have A := H.sharedPos.area R.u1 ⟨R.u_nonempty,le_rfl⟩ R.v1 ⟨R.v_nonempty,le_rfl⟩
  have B := H.splitPos.area R.u1 ⟨R.u_nonempty,le_rfl⟩ R.v1 ⟨R.v_nonempty,le_rfl⟩
  have H0 := (original_same_empty_weight_collision H).2
  rw [Z,Xp,actual_einstein_clock_primitive F _ F0 A,
    actual_einstein_clock_primitive F _ F0 B] at H0
  rw [H0,Real.log_div A.ne' B.ne']
  have K : R.integrate (fun u v=>clockWeight (fun r=>F/(2*r)) (fun _=>F) (H.shared.r u v)*H.J u v)=
      (1/(2*F))*R.integrate (fun u v=>H.J u v/H.shared.r u v) := by
    rw [←R.integrate_const_mul]
    unfold CutRectangle.integrate
    refine intervalIntegral.integral_congr fun u U=>?_ 
    rw [uIcc_of_le R.u_nonempty] at U
    refine intervalIntegral.integral_congr fun v V=>?_
    rw [uIcc_of_le R.v_nonempty] at V
    unfold clockWeight
    field_simp [F0.ne',(H.sharedPos.area u U v V).ne']
  rw [K]
  ring

#print axioms actual_rect_product_measure_readout
#print axioms actual_clock_memory_loaded_trajectory_image
#print axioms actual_einstein_finite_deficit_second_order
#print axioms actual_late_memory_constant_vertical_extension
#print axioms actual_loaded_trajectory_nested_profiles
#print axioms actual_late_pulse_total
#print axioms actual_original_collision_charge_coordinate_clock
#print axioms actual_einstein_clock_primitive
#print axioms original_einstein_finite_readout
end
end SAQG.Sections.Gravity.Collision
