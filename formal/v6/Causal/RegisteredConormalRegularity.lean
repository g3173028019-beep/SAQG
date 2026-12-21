import Causal.RegisteredCellSchlafli

/-! Regularity of the *actual* barycentric inverse-metric conormals.
There is no independent conormal velocity to provide: it is the
derivative of this rational Gram construction on the strict branch. -/
namespace SAQG.Causal.FacetTransport
open Matrix Filter
open scoped Matrix Topology BigOperators
noncomputable section

private theorem polynomial_matrix_det_smooth {m : Type*} [Fintype m] [DecidableEq m]
    (n : WithTop ℕ∞) (G : NorthLengthVariation→Matrix m m ℝ)
    (H : ∀ i j, ContDiff ℝ n (fun d => G d i j)) :
    ContDiff ℝ n (fun d => (G d).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod (fun i _ => H (σ i) i))

theorem registered_cell_edge_gram_smooth (n : WithTop ℕ∞) (s : Bool×Fin 3) (i j : Fin 4) :
    ContDiff ℝ n (fun d => registeredCellEdgeGram d s i j) := by
  unfold registeredCellEdgeGram apexGram
  exact ((north_length_entry_smooth n _ _).add (north_length_entry_smooth n _ _)).sub
    (north_length_entry_smooth n _ _) |>.div_const 2

theorem registered_cell_gram_det_smooth (n : WithTop ℕ∞) (s : Bool×Fin 3) :
    ContDiff ℝ n (fun d => (registeredCellEdgeGram d s).det) :=
  polynomial_matrix_det_smooth n _ (registered_cell_edge_gram_smooth n s)

theorem registered_cell_gram_adjugate_smooth (n : WithTop ℕ∞) (s : Bool×Fin 3) (i j : Fin 4) :
    ContDiff ℝ n (fun d => (registeredCellEdgeGram d s).adjugate i j) := by
  simp_rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact contDiff_const.mul
    (polynomial_matrix_det_smooth n _ (fun a b => registered_cell_edge_gram_smooth n s _ _))

theorem actual_registered_cell_inverse_entry_smooth (n : WithTop ℕ∞)
    (d : NorthLengthVariation) (s : Bool×Fin 3) (D : (registeredCellEdgeGram d s).det≠0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun p => (registeredCellEdgeGram p s)⁻¹ i j) d := by
  have H := ((registered_cell_gram_det_smooth n s).contDiffAt.inv D).mul
    (registered_cell_gram_adjugate_smooth n s i j).contDiffAt
  have E : (fun p => (registeredCellEdgeGram p s)⁻¹ i j) =
      (fun p => ((registeredCellEdgeGram p s).det)⁻¹*(registeredCellEdgeGram p s).adjugate i j) := by
    funext p
    rw [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  rw [E]
  exact H

theorem actual_registered_cell_conormal_smooth (n : WithTop ℕ∞)
    (d : NorthLengthVariation) (s : Bool×Fin 3) (D : (registeredCellEdgeGram d s).det≠0)
    (i j : Fin 5) :
    ContDiffAt ℝ n (fun p => barycentricConormalGram (registeredCellEdgeGram p s) i j) d := by
  unfold barycentricConormalGram
  exact ContDiffAt.sum (fun a _ => ContDiffAt.sum (fun b _ =>
    (contDiffAt_const.mul (actual_registered_cell_inverse_entry_smooth n d s D a b)).mul contDiffAt_const))

theorem actual_registered_cell_conormal_pole_velocity (d : NorthLengthVariation)
    (s : Bool×Fin 3) (D : (registeredCellEdgeGram d s).det≠0) (i j : Fin 5) :
    HasDerivAt (fun t => barycentricConormalGram (registeredCellPoleGramPath d s t) i j)
      (lengthDirectional (fun p => barycentricConormalGram (registeredCellEdgeGram p s) i j)
        d northPoleImpulse) 0 :=
  actual_length_directional_derivative _ _ _
    ((actual_registered_cell_conormal_smooth 1 d s D i j).differentiableAt (by norm_num))

#print axioms actual_registered_cell_conormal_pole_velocity
end
end SAQG.Causal.FacetTransport
