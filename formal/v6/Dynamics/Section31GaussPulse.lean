import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The odd Gauss source for the actual null-coordinate material graph
in original §31.4; not a claim of a nonlinear wave evolution law. -/
namespace SAQG.Full.Dynamics.Section31
open Matrix Filter Set
open scoped Matrix Topology
noncomputable section
set_option maxHeartbeats 630000

def nullGraphMetric (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p^2, p*q-1; p*q-1, q^2]

def nullGraphInverse (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2*p*q-1)⁻¹ • (!![q^2, -(p*q-1); -(p*q-1), p^2])

def nullGraphSecondForm (p q a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a/Real.sqrt (1-2*p*q), 0; 0, b/Real.sqrt (1-2*p*q)]

def nullGraphGaussScalar (p q a b : ℝ) : ℝ :=
  let A : Matrix (Fin 2) (Fin 2) ℝ := nullGraphInverse p q * nullGraphSecondForm p q a b
  Matrix.trace A^2 - Matrix.trace (A*A)

theorem null_graph_metric_inverse (p q : ℝ) (G : 0<1-2*p*q) :
    nullGraphMetric p q * nullGraphInverse p q=1 := by
  have N : 2*p*q-1≠0 := (show 2*p*q-1<0 by linarith).ne
  have N' : -1+p*q*2≠0 := (show -1+p*q*2<0 by linarith).ne
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [nullGraphMetric,nullGraphInverse,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals ring_nf
  all_goals field_simp [N,N']
  all_goals ring

/-- The ambient normal (q,p,1)/sqrt(1−2pq) is unit and orthogonal
to the actual two graph tangents. -/
theorem null_graph_normal_and_two_tangents (p q : ℝ) (G : 0<1-2*p*q) :
    let d := Real.sqrt (1-2*p*q)
    let nU := q/d
    let nV := p/d
    let nY := 1/d
    (-nV)+p*nY=0 ∧ (-nU)+q*nY=0 ∧ (-2)*nU*nV+nY^2=1 := by
  intro d nU nV nY
  have N : d≠0 := (Real.sqrt_pos.2 G).ne'
  have K : d^2=1-2*p*q := Real.sq_sqrt G.le
  refine ⟨?_,?_,?_⟩
  · dsimp [nV,nY]
    ring
  · dsimp [nU,nY]
    ring
  · dsimp only [nU,nV,nY]
    field_simp [N]
    nlinarith only [K]

theorem null_graph_gauss_exact (p q a b : ℝ) (G : 0<1-2*p*q) :
    nullGraphGaussScalar p q a b= -2*a*b/(1-2*p*q)^2 := by
  have N : 2*p*q-1≠0 := (show 2*p*q-1<0 by linarith).ne
  have Q : 1-2*p*q≠0 := G.ne'
  have S : Real.sqrt (1-2*p*q)≠0 := (Real.sqrt_pos.2 G).ne'
  have E := Real.sq_sqrt G.le
  unfold nullGraphGaussScalar nullGraphInverse nullGraphSecondForm
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two,Matrix.mul_apply,smul_eq_mul]
  field_simp [N,Q,S]
  linear_combination (2*a*b*(2*p*q-1)^2)*E

theorem null_graph_gauss_odd_overlap_limit (p q a b : ℝ) :
    Tendsto (fun ε : ℝ=>
      (nullGraphGaussScalar (ε*p) (ε*q) (ε*a) (ε*b)-
       nullGraphGaussScalar (-ε*p) (ε*q) (-ε*a) (ε*b))/(2*ε^2))
      (𝓝[≠] (0:ℝ)) (𝓝 (-2*a*b)) := by
  let A := fun ε : ℝ=> -a*b*((1-2*(ε*p)*(ε*q))⁻¹^2 +
                            (1-2*(-ε*p)*(ε*q))⁻¹^2)
  have C : ContinuousAt A 0 := by unfold A; fun_prop (disch := norm_num)
  have N : A 0= -2*a*b := by unfold A; norm_num; ring
  have P₁ : ∀ᶠ ε : ℝ in 𝓝 0, 0<1-2*(ε*p)*(ε*q) := by
    let f := fun ε : ℝ=>1-2*(ε*p)*(ε*q)
    have F : Continuous f := by unfold f; fun_prop
    have D : 0<f 0 := by unfold f; norm_num
    exact F.continuousAt (Ioi_mem_nhds D)
  have P₂ : ∀ᶠ ε : ℝ in 𝓝 0, 0<1-2*(-ε*p)*(ε*q) := by
    let f := fun ε : ℝ=>1-2*(-ε*p)*(ε*q)
    have F : Continuous f := by unfold f; fun_prop
    have D : 0<f 0 := by unfold f; norm_num
    exact F.continuousAt (Ioi_mem_nhds D)
  rw [← N]
  apply (C.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [nhdsWithin_le_nhds P₁,nhdsWithin_le_nhds P₂,
    self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with ε U V E
  have E0 : ε≠0 := by simpa only [mem_compl_iff,mem_singleton_iff] using E
  unfold A
  rw [null_graph_gauss_exact _ _ _ _ U,null_graph_gauss_exact _ _ _ _ V]
  field_simp [U.ne',V.ne',E0]
  ring

theorem scalar_transfer_cancels_from_odd_readbacks
    (measuredShearSlope measuredMassSlope transfer amplitude : ℂ)
    (H : measuredMassSlope*transfer*amplitude≠0) :
    (measuredShearSlope*transfer*amplitude)/(measuredMassSlope*transfer*amplitude)=
       measuredShearSlope/measuredMassSlope := by
  have A : amplitude≠0 := right_ne_zero_of_mul H
  have T : transfer≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul H)
  rw [mul_div_mul_right _ _ A,mul_div_mul_right _ _ T]

#print axioms null_graph_metric_inverse
#print axioms null_graph_normal_and_two_tangents
#print axioms null_graph_gauss_exact
#print axioms null_graph_gauss_odd_overlap_limit
#print axioms scalar_transfer_cancels_from_odd_readbacks

end
end SAQG.Full.Dynamics.Section31
