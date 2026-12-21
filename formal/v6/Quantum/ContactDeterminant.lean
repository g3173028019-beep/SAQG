import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Matrix.Normed
import Quantum.RotatingGuide
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-! Full finite relative log-determinant second derivative at the
identity, allowing the nonzero local second variation. -/
open Matrix Complex Filter
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
namespace SAQG.Quantum.ContactMatrixNorm

scoped instance (priority := 2000) matrixTopology {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix m n α)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

scoped instance (priority := 2000) matrixAddGroup {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] : AddCommGroup (Matrix m n α) :=
  (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix m n α)).toAddCommGroup

scoped instance (priority := 2000) matrixRealModule {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] [NormedSpace ℝ α] : Module ℝ (Matrix m n α) :=
  (Matrix.normedSpace : NormedSpace ℝ (Matrix m n α)).toModule

end SAQG.Quantum.ContactMatrixNorm

namespace SAQG.Quantum.ContactDeterminant
open scoped SAQG.Quantum.ContactMatrixNorm
open SAQG.Quantum.RotatingGuide
variable {J : Type*} [Fintype J] [DecidableEq J]

def realLogDet (B : Matrix J J ℂ) : ℝ := Real.log B.det.re

private theorem det_contDiff : ContDiff ℝ 2 (fun B : Matrix J J ℂ => B.det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact contDiff_apply_apply ℝ (σ i) i

private theorem realLogDet_contDiff (X : Matrix J J ℂ) (hX : X.det.re ≠ 0) :
    ContDiffAt ℝ 2 realLogDet X :=
  ((Complex.reCLM.contDiff.comp (det_contDiff (J:=J))).contDiffAt).log hX

theorem realLogDet_differentiable (X : Matrix J J ℂ) (hX : X.det.re ≠ 0) :
    DifferentiableAt ℝ realLogDet X :=
  (realLogDet_contDiff X hX).differentiableAt (by norm_num)

private theorem determinant_line_first (C : Matrix J J ℂ) :
    HasDerivAt (fun t : ℂ => (1+t • C).det) C.trace 0 := by
  let P := (Matrix.det (1+(Polynomial.X : Polynomial ℂ) • C.map Polynomial.C)).divX.divX
  have h := (((hasDerivAt_id (0:ℂ)).const_mul C.trace).const_add 1).add
    ((P.hasDerivAt (0:ℂ)).mul (hasDerivAt_pow 2 (0:ℂ)))
  convert h using 1
  · funext t
    exact Matrix.det_one_add_smul t C
  · simp

theorem relLogDet_first (C : Matrix J J ℂ) :
    HasDerivAt (relLogDet C) C.trace.re 0 := by
  have hC : HasDerivAt (fun t : ℝ => (1+(Complex.ofReal t) • C).det) C.trace 0 := by
    simpa using (determinant_line_first C).comp_ofReal (z:=0)
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hC
  have h : HasDerivAt (fun t => Real.log (1+(Complex.ofReal t) • C).det.re) C.trace.re 0 := by
    simpa [Function.comp_def] using hRe.log (by simp)
  exact h

private theorem affineFderiv_first (C : Matrix J J ℂ) :
    fderiv ℝ (realLogDet (J:=J)) 1 C = C.trace.re := by
  have hh := realLogDet_contDiff (1 : Matrix J J ℂ) (by simp)
  have hf := hh.differentiableAt (by norm_num)
  have hC : HasDerivAt (fun t : ℝ => 1+t • C) C 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const C).const_add (1 : Matrix J J ℂ)
    rw [one_smul] at h
    exact h
  have hf' : HasFDerivAt (realLogDet (J:=J)) (fderiv ℝ (realLogDet (J:=J)) 1)
      (1+(0:ℝ) • C) := by rw [zero_smul,add_zero]; exact hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 hC
  have h' : HasDerivAt (relLogDet C) (fderiv ℝ (realLogDet (J:=J)) 1 C) 0 := by
    have he : (fun t : ℝ => realLogDet (1+t • C)) = relLogDet C := by
      funext t
      rw [relLogDet,realLogDet,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      rfl
    rw [← he]
    exact h
  exact h'.unique (relLogDet_first C)

/-- The finite log determinant along any differentiable curve with
the stated two-jet at the identity. The contact is tr C, not inferred
from the special affine calculation. -/
theorem complete_logDet_second
    (K K' : ℝ → Matrix J J ℂ) (B C : Matrix J J ℂ) (hB : B.IsHermitian)
    (h0 : K 0 = 1) (h1 : K' 0 = B)
    (hK : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt K (K' t) t)
    (hK' : HasDerivAt K' C 0) :
    HasDerivAt (deriv (fun t => realLogDet (K t))) (C.trace.re-(B*B).trace.re) 0 := by
  let F := realLogDet (J:=J)
  let DF := fderiv ℝ F
  let Q : ℝ → Matrix J J ℂ := fun t => 1+t • B
  have hQ (t : ℝ) : HasDerivAt Q B t := by
    have h := ((hasDerivAt_id t).smul_const B).const_add (1 : Matrix J J ℂ)
    rw [one_smul] at h
    exact h
  have hq0 : Q 0 = 1 := by simp [Q]
  have hKb : HasDerivAt K B 0 := by simpa only [h1] using hK.self_of_nhds
  have hF : ContDiffAt ℝ 2 F (1 : Matrix J J ℂ) := realLogDet_contDiff _ (by simp)
  have hDF : DifferentiableAt ℝ DF (1 : Matrix J J ℂ) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let W : Matrix J J ℂ →L[ℝ] (Matrix J J ℂ →L[ℝ] ℝ) := fderiv ℝ DF 1
  have hD₀ : HasFDerivAt DF W (1 : Matrix J J ℂ) := hDF.hasFDerivAt
  have hD₁ : HasFDerivAt DF W (K 0) := by simpa only [h0] using hD₀
  have hD₂ : HasFDerivAt DF W (Q 0) := by simpa only [hq0] using hD₀
  have hDk : HasDerivAt (fun t => DF (K t)) (W B) 0 :=
    HasFDerivAt.comp_hasDerivAt (l:=DF) (f:=K) (l':=W) 0 hD₁ hKb
  have hDq : HasDerivAt (fun t => DF (Q t)) (W B) 0 :=
    HasFDerivAt.comp_hasDerivAt (l:=DF) (f:=Q) (l':=W) 0 hD₂ (hQ 0)
  have hKne : ∀ᶠ t : ℝ in 𝓝 0, (K t).det.re ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => (K t).det.re) 0 :=
      (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt.comp hKb.continuousAt
    exact hc.eventually (IsOpen.mem_nhds isOpen_compl_singleton (by simp [h0]))
  have hQne : ∀ᶠ t : ℝ in 𝓝 0, (Q t).det.re ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => (Q t).det.re) 0 :=
      (Complex.continuous_re.comp continuous_id.matrix_det).continuousAt.comp (hQ 0).continuousAt
    exact hc.eventually (IsOpen.mem_nhds isOpen_compl_singleton (by simp [hq0]))
  have hQeq : (fun t => deriv (fun s => F (Q s)) t) =ᶠ[𝓝 0] fun t => DF (Q t) B := by
    filter_upwards [hQne] with t ht
    exact (((realLogDet_contDiff (Q t) ht).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hQ t)).deriv
  have hKeq : (fun t => deriv (fun s => F (K s)) t) =ᶠ[𝓝 0] fun t => DF (K t) (K' t) := by
    filter_upwards [hKne,hK] with t ht hDt
    exact (((realLogDet_contDiff (K t) ht).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hDt).deriv
  have hqLine : (fun t => F (Q t)) = relLogDet B := by
    funext t
    unfold F Q realLogDet relLogDet
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    rfl
  have hq₁ : HasDerivAt (deriv (fun t => F (Q t))) (W B B) 0 := by
    have h := (hDq.clm_apply (hasDerivAt_const (0:ℝ) B)).congr_of_eventuallyEq hQeq
    simpa using h
  have hq₂ : HasDerivAt (deriv (fun t => F (Q t))) (-(B*B).trace.re) 0 := by
    rw [hqLine]
    exact relLogDet_second B hB
  have hW := hq₁.unique hq₂
  have h := (hDk.clm_apply hK').congr_of_eventuallyEq hKeq
  have hTrace : DF 1 C = C.trace.re := affineFderiv_first C
  simpa only [h0,h1,hW,hTrace,sub_eq_add_neg,add_comm] using h

#print axioms relLogDet_first
#print axioms complete_logDet_second
end SAQG.Quantum.ContactDeterminant
