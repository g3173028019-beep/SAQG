import Release.MetricContinuum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Source's first-window continuum determinant diagnostic, with the
regularity required for a positive derivative displayed on the literal
phase. A value-only h^(3/2) asymptotic does not by itself provide this. -/
namespace SAQG.Release.Section32
open SAQG.Release.MetricContinuum Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem threshold_sine_hasDeriv (A : ℝ→ℝ) (h : ℝ)
    (hh : 0<h) (C : DifferentiableAt ℝ A h) :
    HasDerivAt (fun h=>h*Real.sqrt h*A h)
      (Real.sqrt h*((3/2:ℝ)*A h+h*deriv A h)) h := by
  have E := (((hasDerivAt_id h).mul (Real.hasDerivAt_sqrt hh.ne')).mul C.hasDerivAt)
  have sq := Real.sq_sqrt hh.le
  have pos := Real.sqrt_pos.2 hh
  have K : (Real.sqrt h+h*(1/(2*Real.sqrt h)))*A h+(h*Real.sqrt h)*deriv A h=
      Real.sqrt h*((3/2:ℝ)*A h+h*deriv A h) := by
    field_simp [pos.ne']
    nlinarith only [sq,congrArg (fun z=>z*A h) sq]
  simp only [Pi.mul_apply,id_eq,one_mul] at E
  change HasDerivAt (fun t=>t*Real.sqrt t*A t)
    ((Real.sqrt h+h*(1/(2*Real.sqrt h)))*A h+(h*Real.sqrt h)*deriv A h) h at E
  rwa [K] at E

theorem original_first_window_phase_derivative_positive
    (H : ℝ→ℂ) (a : ℝ) (A : ℝ→ℝ) (C : ContDiffAt ℝ 1 A 0) (Apos : 0<A 0)
    (reg : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0≤(H (a+h)).re ∧
      (H (a+h)).im/‖H (a+h)‖=h*Real.sqrt h*A h) :
    ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<deriv (polePhase H) (a+h) := by
  let Q := fun h=>h*Real.sqrt h*A h
  let B := fun h=>Real.arcsin (Q h)/Real.pi
  have CA : ContinuousAt (deriv A) 0 := by
    have h := (C.fderiv_right (by norm_num : (0:ℕ∞ω)+1≤1)).continuousAt.clm_apply
      (continuousAt_const : ContinuousAt (fun _ : ℝ=>(1:ℝ)) 0)
    simpa only [fderiv_apply_one_eq_deriv] using h
  have pos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),0<(3/2:ℝ)*A h+h*deriv A h := by
    have CB : ContinuousAt (fun h=>(3/2:ℝ)*A h+h*deriv A h) 0 :=
      (C.continuousAt.const_mul _).add (continuousAt_id.mul CA)
    have K : 0<(3/2:ℝ)*A 0+(0:ℝ)*deriv A 0 := by
      rw [zero_mul,add_zero]
      positivity
    have P : ({h : ℝ | 0<(3/2:ℝ)*A h+h*deriv A h})∈𝓝 (0:ℝ) :=
      CB.preimage_mem_nhds (t:=Ioi (0:ℝ)) (isOpen_Ioi.mem_nhds K)
    exact mem_nhdsWithin_of_mem_nhds P
  have qlim : Tendsto Q (𝓝 (0:ℝ)) (𝓝 0) := by
    have CB : ContinuousAt Q 0 := (continuousAt_id.mul Real.continuous_sqrt.continuousAt).mul C.continuousAt
    have DD := CB.tendsto
    change Tendsto Q (𝓝 0) (𝓝 ((0:ℝ)*Real.sqrt 0*A 0)) at DD
    simpa only [zero_mul] using DD
  have qsmall : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),Q h∈Ioo (-1:ℝ) 1 :=
    (qlim.mono_left nhdsWithin_le_nhds).eventually (isOpen_Ioo.mem_nhds (by norm_num))
  have Hd : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),DifferentiableAt ℝ A h :=
    mem_nhdsWithin_of_mem_nhds (C.eventually (by norm_num) |>.mono
      fun h hC=>hC.differentiableAt (by norm_num))
  have qEq : (fun h=>polePhase H (a+h))=ᶠ[𝓝[>] (0:ℝ)] B := by
    filter_upwards [reg] with h hh
    change (H (a+h)).arg/Real.pi=Real.arcsin (Q h)/Real.pi
    rw [Complex.arg,ite_eq_left hh.1,hh.2]
  filter_upwards [pos,qsmall,Hd,(eventually_eventually_nhdsWithin.2 qEq),
    self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with h hp hx hD hE hh
  have dh : 0<h := hh
  have Ed : (fun t=>polePhase H (a+t))=ᶠ[𝓝 h] B := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hh)] at hE
  have D := ((Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne).comp h
    (threshold_sine_hasDeriv A h dh hD)).div_const Real.pi
  rw [←deriv_comp_const_add (polePhase H) a h,Ed.deriv_eq]
  change 0<deriv (fun x=>(Real.arcsin ∘ Q) x/Real.pi) h
  rw [D.deriv]
  have hsq : 0<1-(Q h)^2 := by
    nlinarith only [mul_pos (show 0<1-Q h by linarith [hx.2])
      (show 0<1+Q h by linarith [hx.1])]
  exact div_pos (mul_pos (one_div_pos.mpr (Real.sqrt_pos.2 hsq))
    (mul_pos (Real.sqrt_pos.2 dh) hp)) Real.pi_pos

#print axioms original_first_window_phase_derivative_positive
end
end SAQG.Release.Section32
