import Quantum.Section07FiniteRail
import Mathlib.Tactic.Module

/-! §7 the rail's actual squared mismatch \| (P−K)ψ \|² in the same
lever eigenframe, and the quantitative upper bound from cg:upper. -/
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators Matrix
open Matrix WithLp
namespace SAQG.Quantum.Section07
open MatrixClock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_actual_squared_mismatch (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) :
    ‖(P:ℂ) • ψ-C.K.toEuclideanLin ψ‖^2=
      ∑ i,finiteLeverWeights C ψ i*(P-C.K_hermitian.eigenvalues i)^2 := by
  let U := (C.K_hermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let d (i : ι) := C.K_hermitian.eigenvalues i
  let D := diagonal (fun i=>(d i:ℂ))
  have hU : U*Uᴴ=1 := Unitary.coe_mul_star_self C.K_hermitian.eigenvectorUnitary
  have hU' : Uᴴ*U=1 := Unitary.coe_star_mul_self C.K_hermitian.eigenvectorUnitary
  have hu : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr
    (by change Uᴴᴴ*Uᴴ=1; rw [Matrix.conjTranspose_conjTranspose,hU])
  let f := act Uᴴ ψ
  have hK : C.K=U*D*Uᴴ := C.K_hermitian.spectral_theorem
  have hKact : act Uᴴ (C.K.toEuclideanLin ψ)=act D f := by
    change act Uᴴ (act C.K ψ)=_
    rw [hK,act_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,hU',Matrix.one_mul,←act_mul]
  have hV : act Uᴴ ((P:ℂ) • ψ-C.K.toEuclideanLin ψ)
      =(P:ℂ) • f-act D f := by
    change Uᴴ.toEuclideanLin ((P:ℂ) • ψ-C.K.toEuclideanLin ψ)=_
    rw [map_sub,map_smul]
    change (P:ℂ) • f-act Uᴴ (C.K.toEuclideanLin ψ)=_
    rw [hKact]
  rw [←act_preserves_norm Uᴴ hu,hV,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl (fun i _=>?_ )
  have hDi : (act D f) i=(d i:ℂ)*f i := by
    change (D *ᵥ ofLp f) i=_
    exact Matrix.mulVec_diagonal _ _ _
  change ‖(P:ℂ)*f i-(act D f) i‖^2=‖f i‖^2*(P-d i)^2
  rw [hDi,←sub_mul,norm_mul,mul_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]

theorem original_actual_rail_upper_from_mismatch (C : ClockSpec ι) (P : ℝ) (ψ : Guide ι) :
    measuredExpectation (C.railInGuide P).toEuclideanLin ψ≤
      ‖(P:ℂ) • ψ-C.K.toEuclideanLin ψ‖^2/(2*C.inertia) := by
  rw [original_actual_rail_expectation,original_actual_squared_mismatch]
  exact finite_rail_expectation_upper (finiteLeverWeights C ψ)
    (fun i=>P-C.K_hermitian.eigenvalues i) C.inertia C.rateCap C.inertia_pos C.rateCap_pos
    (finite_lever_weights_nonnegative C ψ)

#print axioms original_actual_squared_mismatch
#print axioms original_actual_rail_upper_from_mismatch
end SAQG.Quantum.Section07
