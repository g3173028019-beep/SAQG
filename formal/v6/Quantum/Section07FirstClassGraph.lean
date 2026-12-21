import Quantum.Section07SharingGraph
import Mathlib.Analysis.Calculus.MeanValue

/-! Original §7.6 canonical opening graph. The actual edge constraints
are first class; their Hamiltonian flow is a literal opposite shift
of openings and conserves all specific momenta. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SAQG.Quantum.Section07

variable {N : Type*} [DecidableEq N]

def varyCoordinate (x : N→ℝ) (i : N) (t : ℝ) : N→ℝ :=
  fun j=>x j+t*(if j=i then 1 else 0)

section Finite
variable [Fintype N]

def canonicalOpeningPoisson (F G : (N→ℝ)→(N→ℝ)→ℝ) (q p : N→ℝ) : ℝ :=
  ∑ i, ((deriv (fun t=>F (varyCoordinate q i t) p) 0)*
       (deriv (fun t=>G q (varyCoordinate p i t)) 0)-
       (deriv (fun t=>F q (varyCoordinate p i t)) 0)*
       (deriv (fun t=>G (varyCoordinate q i t) p) 0))

theorem original_momentum_functions_poisson_commute (F G : (N→ℝ)→ℝ) (q p : N→ℝ) :
    canonicalOpeningPoisson (fun _ p' => F p') (fun _ p' => G p') q p=0 := by
  simp [canonicalOpeningPoisson,deriv_const]

theorem original_edge_constraints_commute (a b c d : N) (q p : N→ℝ) :
    canonicalOpeningPoisson (fun _=>edgeCharge a b) (fun _=>edgeCharge c d) q p=0 :=
  original_momentum_functions_poisson_commute _ _ q p

omit [Fintype N] in
theorem original_edge_constraint_derivative (a b i : N) (p : N→ℝ) :
    HasDerivAt (fun t=>edgeCharge a b (varyCoordinate p i t)) (signedEdge a b i) 0 := by
  have ha : HasDerivAt (fun t : ℝ=>p a+t*(if a=i then 1 else 0)) (if a=i then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (if a=i then (1:ℝ) else 0)).const_add (p a)
  have hb : HasDerivAt (fun t : ℝ=>p b+t*(if b=i then 1 else 0)) (if b=i then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (if b=i then (1:ℝ) else 0)).const_add (p b)
  have hA : (if a=i then (1:ℝ) else 0)=(if i=a then (1:ℝ) else 0)  := by
    by_cases h : a=i
    · subst i; rfl
    · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]
  have hB : (if b=i then (1:ℝ) else 0)=(if i=b then (1:ℝ) else 0)  := by
    by_cases h : b=i
    · subst i; rfl
    · simp only [ite_eq_right h,ite_eq_right (Ne.symm h)]
  rw [signedEdge,←hA,←hB]
  exact HasDerivAt.sub ha hb

def edgeOpeningHamiltonFlow (a b : N) (q : N→ℝ) (t : ℝ) : N→ℝ :=
  fun i=>q i+t*signedEdge a b i

theorem original_actual_edge_hamilton_flow (a b i : N) (q p : N→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>edgeOpeningHamiltonFlow a b q s i)
      (deriv (fun s=>edgeCharge a b (varyCoordinate p i s)) 0) t ∧
    HasDerivAt (fun _ : ℝ=>p i)
      (-deriv (fun s=>(fun (_ : N→ℝ)=>edgeCharge a b p)
        (varyCoordinate (edgeOpeningHamiltonFlow a b q t) i s)) 0) t ∧
    (∑ k,edgeOpeningHamiltonFlow a b q t k)=∑ k,q k := by
  rw [(original_edge_constraint_derivative a b i p).deriv]
  refine ⟨?_,?_,?_⟩
  · simpa [edgeOpeningHamiltonFlow] using
      ((hasDerivAt_id t).mul_const (signedEdge a b i)).const_add (q i)
  · simpa using (hasDerivAt_const t (p i))
  · unfold edgeOpeningHamiltonFlow
    rw [Finset.sum_add_distrib,←Finset.mul_sum,original_signed_edge_sum,mul_zero,add_zero]

end Finite

#print axioms original_momentum_functions_poisson_commute
#print axioms original_edge_constraints_commute
#print axioms original_actual_edge_hamilton_flow
end SAQG.Quantum.Section07
