import Dynamics.RingTraceExposure
import Dynamics.Section16StaticTrace

/-! A compact real ramp transports the original four-corner heat trace
to arbitrary continuous second-derivative probes. This file proves the
scalar ramp primitive and the exact same loaded spectral heat trace. -/
namespace SAQG.Full.Dynamics.Section16RampHeat
open MeasureTheory Set Filter SAQG.Quantum Matrix NormedSpace
open SAQG.Full.Dynamics.Section16StaticTrace
open scoped Topology Interval Matrix Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 950000

def ramp (m y : ℝ) : ℝ := max (m-y) 0

theorem scalar_ramp_laplace (d U m t : ℝ) (hd : d≤m) (hU : m≤U) (ht : 0<t) :
    (∫ y in Icc d U, ramp m y*Real.exp (-t*y)) =
      (Real.exp (-t*m)-Real.exp (-t*d)+t*(m-d)*Real.exp (-t*d))/t^2 := by
  let f : ℝ→ℝ := fun y=> ramp m y*Real.exp (-t*y)
  let g : ℝ→ℝ := fun y=> (m-y)*Real.exp (-t*y)
  let P : ℝ→ℝ := fun y=> Real.exp (-t*y)*((y-m)/t+1/t^2)
  have hf : Continuous f := by unfold f ramp; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hP (y : ℝ) : HasDerivAt P (g y) y := by
    have he : HasDerivAt (fun z : ℝ=>Real.exp (-t*z)) (Real.exp (-t*y)*(-t)) y := by
      have H := (Real.hasDerivAt_exp (-t*y)).comp y ((hasDerivAt_id y).const_mul (-t))
      change HasDerivAt (fun z : ℝ=>Real.exp (-t*z)) (Real.exp (-t*y)*((-t)*1)) y at H
      simpa only [mul_one] using H
    have ha : HasDerivAt (fun z : ℝ=>(z-m)/t+1/t^2) (1/t) y :=
      (((hasDerivAt_id y).sub_const m).div_const t).add_const _
    have H := he.mul ha
    change HasDerivAt P _ y at H
    convert H using 1
    dsimp [g]
    field_simp [ht.ne']
    ring
  have hdm : (∫ y in d..m, f y)=∫ y in d..m, g y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hd] at hy
    simp [f,g,ramp,max_eq_left (sub_nonneg.mpr hy.2)]
  have hmU : (∫ y in m..U, f y)=0 := by
    calc
      _ = ∫ _y in m..U, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hU] at hy
        simp [f,ramp,max_eq_right (sub_nonpos.mpr hy.1)]
      _ = _ := intervalIntegral.integral_zero
  change (∫ y in Icc d U, f y)=_
  rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le (hd.trans hU),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable d m)
      (hf.intervalIntegrable m U),hdm,hmU,add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hP y) (hg.intervalIntegrable d m)]
  dsimp only [P]
  field_simp [ht.ne']
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loaded_heat_trace_eq_spectral_sum (S : SpectralPort ι) (c t : ℝ) (hc : 0≤c) :
    loadedHeatTrace S t c = ∑ i, Real.exp (-t*(loadedPort S c hc).mass i) := by
  let f := fun q : ℝ=>Real.exp (-t*q)
  let B := loadedSquaredMass S c
  let h := (loaded_posDef S c hc).isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let d := fun i=>f ((loadedPort S c hc).mass i)
  have hExp : cfc f B=exp ((-t) • B) := by
    unfold f
    rw [cfc_comp_const_mul (-t) Real.exp B (by fun_prop) h.isSelfAdjoint]
    exact CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all (-t)).smul h.isSelfAdjoint)
  have hC : cfc f B=U*diagonal d*Uᵀ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id]
    change U*diagonal d*star U=_
    rw [transpose_star_real]
  have hU : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  change (exp ((-t) • B)).trace=_
  rw [← hExp,hC,Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.trace_diagonal]

#print axioms scalar_ramp_laplace
#print axioms loaded_heat_trace_eq_spectral_sum
end
end SAQG.Full.Dynamics.Section16RampHeat
