import Dynamics.RingHeat
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Noncommutative Duhamel identities for the same affine loaded
mass matrix. No commutation of two different load values is used. -/
noncomputable section
open MeasureTheory Filter NormedSpace
open scoped Topology Matrix Matrix.Norms.L2Operator
namespace SAQG.Full.Dynamics

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem continuous_exp_real : Continuous (exp : A → A) :=
  continuous_iff_continuousAt.2 (fun z => (exp_analytic (𝕂:=ℝ) z).continuousAt)

theorem exp_sub_eq_duhamel (X Y : A) :
    exp Y - exp X = ∫ u in (0:ℝ)..1, exp ((1-u) • X) * (Y-X) * exp (u • Y) := by
  let f := fun u : ℝ => exp ((1-u) • X) * exp (u • Y)
  let g := fun u : ℝ => exp ((1-u) • X) * (Y-X) * exp (u • Y)
  have h (u : ℝ) : HasDerivAt f (g u) u := by
    have H : HasDerivAt (fun u : ℝ => 1-u) (-1) u := by
      change HasDerivAt ((fun _ : ℝ => (1:ℝ)) - id) (-1) u
      simpa only [zero_sub] using (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)
    have hX : HasDerivAt (fun z : ℝ => exp ((1-z) • X))
        (-(exp ((1-u) • X) * X)) u := by
      simpa only [Function.comp_def,neg_smul,one_smul] using
        (hasDerivAt_exp_smul_const X (1-u)).scomp u H
    have hY := hasDerivAt_exp_smul_const' Y u
    unfold f g
    convert hX.mul hY using 1
    noncomm_ring
  have hg : Continuous g := by
    have hc : Continuous (exp : A → A) := continuous_exp_real
    unfold g
    fun_prop
  simpa [f,g] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h u)
      (hg.intervalIntegrable 0 1)).symm

def affineExpDuhamel (X B : A) (c : ℝ) : A :=
  ∫ u in (0:ℝ)..1,
    exp ((1-u) • (X+c • B)) * B * exp (u • (X+c • B))

theorem affine_exp_hasDerivAt (X B : A) (c : ℝ) :
    HasDerivAt (fun d : ℝ => exp (X+d • B)) (affineExpDuhamel X B c) c := by
  let g := fun h u : ℝ => exp ((1-u) • (X+c • B)) * B * exp (u • (X+(c+h) • B))
  have hcont : Continuous (Function.uncurry g) := by
    have hc : Continuous (exp : A → A) := continuous_exp_real
    unfold g Function.uncurry
    fun_prop
  have hg := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hcont 0 1
  have hlim : Tendsto (fun h => ∫ u in (0:ℝ)..1, g h u) (𝓝[≠] 0)
      (𝓝 (affineExpDuhamel X B c)) := by
    have hG : Tendsto (fun h => ∫ u in (0:ℝ)..1, g h u) (𝓝[≠] (0:ℝ))
        (𝓝 (∫ u in (0:ℝ)..1, g 0 u)) :=
      hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [affineExpDuhamel,g,add_zero] using hG
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  change (∫ u in (0:ℝ)..1, g h u) = h⁻¹ • (exp (X+(c+h) • B) - exp (X+c • B))
  rw [exp_sub_eq_duhamel,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro u hu
  unfold g
  rw [show X+(c+h) • B-(X+c • B) = h • B by rw [add_smul]; abel]
  dsimp only
  rw [mul_smul_comm,smul_mul_assoc,smul_smul,inv_mul_cancel₀ hn,one_smul]

end Algebra

#print axioms exp_sub_eq_duhamel
#print axioms affine_exp_hasDerivAt
section Matrix
open Matrix SAQG.Quantum
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def traceCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨traceLinearMap ι ℝ ℝ, (traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional⟩

theorem affine_trace_exp_hasDerivAt (X B : Matrix ι ι ℝ) (c : ℝ) :
    HasDerivAt (fun d : ℝ => trace (exp (X+d • B)))
      (trace (B * exp (X+c • B))) c := by
  let Y := X+c • B
  let f := fun u : ℝ => exp ((1-u) • Y) * B * exp (u • Y)
  have h := (traceCLM (ι:=ι)).hasFDerivAt.comp_hasDerivAt c (affine_exp_hasDerivAt X B c)
  have hf : Continuous f := by
    have hc : Continuous (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := continuous_exp_real
    unfold f
    fun_prop
  have he (u : ℝ) : trace (f u) = trace (B * exp Y) := by
    let : NormedAlgebra ℚ (Matrix ι ι ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
    unfold f
    rw [trace_mul_cycle,trace_mul_comm (exp (u • Y) * exp ((1-u) • Y))]
    rw [← exp_add_of_commute (((Commute.refl Y).smul_left u).smul_right (1-u)),← add_smul]
    simp
  have hEq : traceCLM (affineExpDuhamel X B c) = trace (B * exp Y) := by
    change traceCLM (∫ u in (0:ℝ)..1, f u) = _
    rw [← traceCLM.intervalIntegral_comp_comm (hf.intervalIntegrable 0 1)]
    change (∫ u in (0:ℝ)..1, trace (f u)) = _
    simp_rw [he]
    simp
  rw [hEq] at h
  exact h

theorem affine_trace_exp_first_hasDerivAt (X B : Matrix ι ι ℝ) (c : ℝ) :
    HasDerivAt (fun d : ℝ => trace (B * exp (X+d • B)))
      (∫ u in (0:ℝ)..1,
        trace (B * exp ((1-u) • (X+c • B)) * B * exp (u • (X+c • B)))) c := by
  let L := (traceCLM (ι:=ι)).comp (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) B)
  let f := fun u : ℝ => exp ((1-u) • (X+c • B)) * B * exp (u • (X+c • B))
  have hf : Continuous f := by
    have hc : Continuous (exp : Matrix ι ι ℝ → Matrix ι ι ℝ) := continuous_exp_real
    unfold f
    fun_prop
  have h := L.hasFDerivAt.comp_hasDerivAt c (affine_exp_hasDerivAt X B c)
  have hEq : L (affineExpDuhamel X B c) =
      ∫ u in (0:ℝ)..1, trace (B * exp ((1-u) • (X+c • B)) * B * exp (u • (X+c • B))) := by
    change L (∫ u in (0:ℝ)..1, f u) = _
    rw [← L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro u _
    change trace (B * f u) = _
    unfold f
    simp only [Matrix.mul_assoc]
  rw [hEq] at h
  exact h

theorem rankOne_heat_trace (v : ι → ℝ) (A B : Matrix ι ι ℝ) :
    trace (vecMulVec v v * A * vecMulVec v v * B) =
      (v ⬝ᵥ (A *ᵥ v))*(v ⬝ᵥ (B *ᵥ v)) := by
  rw [Matrix.mul_assoc (vecMulVec v v) A (vecMulVec v v),Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,Matrix.smul_mul,
    Matrix.trace_smul,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec]
  have hc (E : Matrix ι ι ℝ) : v ⬝ᵥ (v ᵥ* E) = v ⬝ᵥ (E *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hc B,smul_eq_mul]

theorem loaded_heat_port (S : SAQG.Quantum.SpectralPort ι) (c t : ℝ) (hc : 0 ≤ c) :
    spectralColumn S ⬝ᵥ ((exp ((-t) • loadedSquaredMass S c)) *ᵥ spectralColumn S) =
      ∑ i, (loadedPort S c hc).p i * Real.exp (-t*(loadedPort S c hc).mass i) := by
  let f := fun q : ℝ => Real.exp (-t*q)
  let v := spectralColumn S
  let P := loadedPort S c hc
  let h := (loaded_posDef S c hc).isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hExp : cfc f (loadedSquaredMass S c) = exp ((-t) • loadedSquaredMass S c) := by
    unfold f
    rw [cfc_comp_const_mul (-t) Real.exp (loadedSquaredMass S c) (by fun_prop) h.isSelfAdjoint]
    exact CFC.real_exp_eq_normedSpace_exp ((IsSelfAdjoint.all (-t)).smul h.isSelfAdjoint)
  have hC : cfc f (loadedSquaredMass S c) =
      U * diagonal (fun i => f (P.mass i)) * Uᵀ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rw [RCLike.ofReal_real_eq_id]
    change U * diagonal (fun i => f (P.mass i)) * star U = _
    rw [transpose_star_real]
  rw [← hExp,hC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]
  change ((Uᵀ *ᵥ v) ⬝ᵥ (diagonal (fun i => f (P.mass i))) *ᵥ (Uᵀ *ᵥ v)) =
    ∑ i, P.p i*f (P.mass i)
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  change (Uᵀ *ᵥ v) i * (f (P.mass i) * (Uᵀ *ᵥ v) i) =
    ((Uᵀ *ᵥ v) i)^2 * f (P.mass i)
  ring

/-- First proper-time heat-trace derivative is the loaded port
with the original rank-one column. -/
theorem loadedTrace_first_deriv (S : SAQG.Quantum.SpectralPort ι) (t c : ℝ) :
    HasDerivAt (fun d => trace (exp ((-t) • loadedSquaredMass S d)))
      (-t*(spectralColumn S ⬝ᵥ (exp ((-t) • loadedSquaredMass S c)) *ᵥ spectralColumn S)) c := by
  let v := spectralColumn S
  let V := vecMulVec v v
  let X : Matrix ι ι ℝ := (-t) • diagonal (fun i => S.mass i^2)
  let B : Matrix ι ι ℝ := (-t) • V
  have hArg (d : ℝ) : X+d • B = (-t) • loadedSquaredMass S d := by
    unfold X B V v loadedSquaredMass
    rw [smul_add,smul_comm d (-t)]
  have h := affine_trace_exp_hasDerivAt X B c
  simp_rw [hArg] at h
  have he : trace (B * exp ((-t) • loadedSquaredMass S c)) =
      -t*(v ⬝ᵥ (exp ((-t) • loadedSquaredMass S c)) *ᵥ v) := by
    unfold B V
    rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,
      Matrix.dotProduct_mulVec,dotProduct_comm]
    rfl
  rw [he] at h
  exact h

/-- Exact second affine heat-trace derivative before exposure
integration, on the original noncommuting loaded matrix. -/
theorem loadedTrace_second_deriv (S : SAQG.Quantum.SpectralPort ι) (t c : ℝ) :
    HasDerivAt (fun d => deriv (fun e => trace (exp ((-t) • loadedSquaredMass S e))) d)
      (t^2 * ∫ u in (0:ℝ)..1,
        (spectralColumn S ⬝ᵥ (exp ((-((1-u)*t)) • loadedSquaredMass S c)) *ᵥ spectralColumn S) *
        (spectralColumn S ⬝ᵥ (exp ((-(u*t)) • loadedSquaredMass S c)) *ᵥ spectralColumn S)) c := by
  let v := spectralColumn S
  let V := vecMulVec v v
  let X : Matrix ι ι ℝ := (-t) • diagonal (fun i => S.mass i^2)
  let B : Matrix ι ι ℝ := (-t) • V
  have hArg (d : ℝ) : X+d • B = (-t) • loadedSquaredMass S d := by
    unfold X B V v loadedSquaredMass
    rw [smul_add,smul_comm d (-t)]
  have hD (d : ℝ) : deriv (fun e => trace (exp ((-t) • loadedSquaredMass S e))) d =
      trace (B * exp (X+d • B)) := by
    simpa only [hArg] using (affine_trace_exp_hasDerivAt X B d).deriv
  simp_rw [hD]
  have hh := affine_trace_exp_first_hasDerivAt X B c
  have he :
      (∫ u in (0:ℝ)..1, trace (B * exp ((1-u) • (X+c • B)) * B * exp (u • (X+c • B)))) =
      t^2 * ∫ u in (0:ℝ)..1,
        (v ⬝ᵥ (exp ((-((1-u)*t)) • loadedSquaredMass S c)) *ᵥ v) *
        (v ⬝ᵥ (exp ((-(u*t)) • loadedSquaredMass S c)) *ᵥ v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [hArg,smul_smul,smul_smul]
    have ha : (1-u)*(-t) = -((1-u)*t) := by ring
    have hb : u*(-t) = -(u*t) := by ring
    rw [ha,hb]
    unfold B V
    simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    rw [rankOne_heat_trace]
    ring
  rw [he] at hh
  exact hh

end Matrix

#print axioms affine_trace_exp_first_hasDerivAt
#print axioms loaded_heat_port
#print axioms loadedTrace_second_deriv
end SAQG.Full.Dynamics
