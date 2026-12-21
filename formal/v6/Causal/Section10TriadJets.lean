import Causal.Section10GeometricCharge
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! §10.5 full oriented triad variations. No diagonal/frozen-normal
replacement is used. Relative displacement S is arbitrary and determines
the actual affine frame path e(1+tS). -/
open Matrix Polynomial
open scoped Matrix Matrix.Norms.Operator
namespace SAQG.Causal.Section10
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Triad" => Matrix (Fin 3) (Fin 3) ℝ
noncomputable section

def actualTriadPath (e S : Triad) (t : ℝ) : Triad := e*(1+t • S)
def actualTriadMetric (e : Triad) : Triad := e*eᵀ
def actualDensitizedCofactor (e : Triad) : Triad := e.adjugateᵀ

def triadTransposeCLM : Triad →L[ℝ] Triad :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap

theorem actual_triad_column_path_first (e S : Triad) :
    HasDerivAt (actualTriadPath e S) (e*S) 0 := by
  have h := (hasDerivAt_id (0:ℝ)).smul_const S
  have W := (h.const_add (1:Triad)).const_mul e
  simpa only [actualTriadPath,id_eq,one_smul,zero_mul,zero_add] using! W

theorem actual_triad_spatial_metric_first (e S : Triad) :
    HasDerivAt (fun t => actualTriadMetric (actualTriadPath e S t))
      (e*(S+Sᵀ)*eᵀ) 0 := by
  have T := actual_triad_column_path_first e S
  have A := triadTransposeCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) T
  change HasDerivAt (fun t => (actualTriadPath e S t)ᵀ) (e*S)ᵀ 0 at A
  have H := T.mul A
  have X : e*S*(actualTriadPath e S 0)ᵀ+actualTriadPath e S 0*(e*S)ᵀ =
      e*(S+Sᵀ)*eᵀ := by
    simp [actualTriadPath, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  exact H.congr_deriv X

private theorem triadRelativeDet_first (S : Triad) :
    HasDerivAt (fun t : ℝ => (1+t • S : Triad).det) S.trace 0 := by
  let P := (Matrix.det (1+(Polynomial.X : ℝ[X]) • S.map Polynomial.C)).divX.divX
  have E : (fun t : ℝ => (1+t • S : Triad).det) =
      fun t => 1+S.trace*t+P.eval t*t^2 := funext (fun t => Matrix.det_one_add_smul t S)
  rw [E]
  have h := ((hasDerivAt_id (0:ℝ)).const_mul S.trace).const_add 1
  have R := P.hasDerivAt (0:ℝ)
  have H := h.add (R.mul ((hasDerivAt_id (0:ℝ)).pow 2))
  simpa using! H

theorem actual_triad_volume_first (e S : Triad) :
    HasDerivAt (fun t => (actualTriadPath e S t).det) (e.det*S.trace) 0 := by
  simpa only [actualTriadPath, Matrix.det_mul] using (triadRelativeDet_first S).const_mul e.det

theorem positive_triad_proper_volume (e : Triad) (h : 0<e.det) :
    Real.sqrt (actualTriadMetric e).det=e.det := by
  rw [actualTriadMetric, Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self h.le]

private theorem triadRelativeInv_first (S : Triad) :
    HasDerivAt (fun t : ℝ => (1+t • S : Triad)⁻¹) (-S) 0 := by
  have h := (hasDerivAt_id (0:ℝ)).smul_const S
  have T : HasDerivAt (fun t : ℝ => (1+t • S : Triad)) S 0 := by
    simpa only [id_eq,one_smul] using! h.const_add (1:Triad)
  have U := hasFDerivAt_ringInverse (𝕜:=ℝ) (1:Triadˣ)
  have H : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.mulLeftRight ℝ Triad 1 1))
      ((fun t : ℝ => (1+t • S : Triad)) 0) := by
    simpa using U
  have W := H.comp_hasDerivAt (0:ℝ) T
  simpa [Matrix.nonsing_inv_eq_ringInverse, ContinuousLinearMap.mulLeftRight, Function.comp_def] using! W

private theorem cofactor_eq_unit_inv (e : Triad) (he : e.det≠0) :
    actualDensitizedCofactor e = e.det • (e⁻¹)ᵀ := by
  have W := Matrix.mul_adjugate e
  have U := isUnit_iff_ne_zero.mpr he
  have V := congrArg (fun A => e⁻¹ * A) W
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ U, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at V
  rw [actualDensitizedCofactor,V,Matrix.transpose_smul]

theorem actual_densitized_cofactor_first (e S : Triad) (he : e.det≠0) :
    HasDerivAt (fun t => actualDensitizedCofactor (actualTriadPath e S t))
      (e.det • ((e⁻¹)ᵀ * (S.trace • (1:Triad)-Sᵀ))) 0 := by
  have A := actual_triad_volume_first e S
  have B := triadRelativeInv_first S
  have T := (triadTransposeCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) B).const_mul (e⁻¹)ᵀ
  have X := A.smul T
  have q : (fun t : ℝ => (actualTriadPath e S t).det •
      ((e⁻¹)ᵀ*((1+t • S : Triad)⁻¹)ᵀ)) =ᶠ[nhds 0]
      fun t => actualDensitizedCofactor (actualTriadPath e S t) := by
    have C := (triadRelativeDet_first S).continuousAt
    have Z : (fun t : ℝ => (1+t • S : Triad).det) 0≠0 := by simp
    filter_upwards [C.eventually_ne Z] with t ht
    have R : (actualTriadPath e S t).det≠0 := by
      rw [actualTriadPath,Matrix.det_mul]
      exact mul_ne_zero he ht
    rw [cofactor_eq_unit_inv _ R,actualTriadPath,Matrix.mul_inv_rev,Matrix.transpose_mul]
  have X' : HasDerivAt (fun t => (actualTriadPath e S t).det •
        ((e⁻¹)ᵀ * ((1+t • S : Triad)⁻¹)ᵀ))
      (e.det • ((e⁻¹)ᵀ * (S.trace • (1:Triad)-Sᵀ))) 0 := by
    refine X.congr_deriv ?_
    change (actualTriadPath e S 0).det • ((e⁻¹)ᵀ*(-S)ᵀ) +
      (e.det*S.trace) • ((e⁻¹)ᵀ*((1+(0:ℝ) • S : Triad)⁻¹)ᵀ) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
    simp [actualTriadPath, sub_eq_add_neg, add_comm]
  exact X'.congr_of_eventuallyEq q.symm

end
end SAQG.Causal.Section10

#print axioms SAQG.Causal.Section10.actual_triad_spatial_metric_first
#print axioms SAQG.Causal.Section10.actual_triad_volume_first
#print axioms SAQG.Causal.Section10.positive_triad_proper_volume
#print axioms SAQG.Causal.Section10.actual_densitized_cofactor_first
