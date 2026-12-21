import Gravity.Section09HamiltonNativeLinearity

/-! Assemble already-weighted native pieces. This variant deliberately
does not assume an unweighted solve extends smoothly off a patch:
only the product of the target partition with the request has the
transported support required for its native zero extension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter
open scoped Topology BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

section Glue
variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def actualPreweightedInverse {n : ℕ}
    (piece : Fin n→E→F→ₗ[ℝ]E) (outside : E→F→ₗ[ℝ]E) (x : E) :
    F→ₗ[ℝ]E := outside x + ∑ i,piece i x

/-- The local hypotheses are on the actual partitioned pieces, not
any unweighted extension. The exact row field is χ·θᵢ·k, including
the value zero at inactive sites. -/
theorem original_Hamilton_preweighted_eleven_inverse_jointly_tame {n : ℕ}
    (p : TameFrechetGrade E) (T : PhysicalTarget F)
    (U : Set E) (openU : IsOpen U) (D : E→E→ₗ[ℝ]F)
    (θ : Fin n→PhysicalTargetWeight) (χ : TorusCover→ℝ)
    (partition : ∀ q,χ q≠0→∑ i,(θ i).value q=1)
    (piece : Fin n→E→F→ₗ[ℝ]E) (outside : E→F→ₗ[ℝ]E)
    (pieceRows : ∀ x∈U,∀ k i q r,T.read (D x (piece i x k)) q r=
      χ q*T.read (physicalTargetMultiplier T (θ i) k) q r)
    (outsideRows : ∀ x∈U,∀ k q r,T.read (D x (outside x k)) q r=(1-χ q)*T.read k q r)
    (pieceTame : ∀ i,SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>piece i z.1 z.2))
    (outsideTame : SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ) (fun z : E×F=>outside z.1 z.2)) :
    (∀ x∈U,∀ k,D x (actualPreweightedInverse piece outside x k)=k) ∧
    SmoothTameOn (productGrade (fun j=>p.seminorms j) T.grade)
      (fun j=>p.seminorms j) (U ×ˢ univ)
      (fun z : E×F=>actualPreweightedInverse piece outside z.1 z.2) := by
  let : IsTopologicalAddGroup E := p.topologicalAdd
  constructor
  · intro x hx k
    apply T.separate
    funext q r
    simp only [actualPreweightedInverse,LinearMap.add_apply,LinearMap.sum_apply,map_add,map_sum,
      Pi.add_apply,Finset.sum_apply,outsideRows x hx,pieceRows x hx,original_eleven_target_split_read]
    have eq :
        (∑ j,χ q*((θ j).value q*T.read k q r)) =
          χ q*(∑ j,(θ j).value q)*T.read k q r := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [eq]
    by_cases h : χ q=0
    · simp [h]
    · rw [partition q h]; ring
  · let P := productGrade (fun j=>p.seminorms j) T.grade
    let V : Set (E×F) := U ×ˢ univ
    have pm : ∀ z,Monotone (fun j=>P j z) := by
      intro z a b hab
      exact add_le_add (p.increasing hab z.1) (T.graded.increasing hab z.2)
    have pn : ∀ j z,0≤P j z :=
      fun j z=>add_nonneg (apply_nonneg (p.seminorms j) z.1) (apply_nonneg (T.graded.seminorms j) z.2)
    have finite := smoothTameOn_actual_finite_sum P p.seminorms pm pn V
      (openU.prod isOpen_univ) (Finset.univ : Finset (Fin n))
      (fun i (z : E×F)=>piece i z.1 z.2) (fun i _=>pieceTame i)
    simpa only [actualPreweightedInverse,LinearMap.add_apply,LinearMap.sum_apply] using
      smoothTameOn_actual_sum_pair P p.seminorms pm V outsideTame finite
end Glue

theorem original_eleven_target_native_pullback_symmetric
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (k : H→HamiltonPhysicalRow→ℝ)
    (q : H) (i j : Fin 4) :
    actualMaterialTensorPullback Φ d e (fun p=>(decodeHamiltonPhysical (k p)).1) q i j =
      actualMaterialTensorPullback Φ d e (fun p=>(decodeHamiltonPhysical (k p)).1) q j i := by
  simp only [actualMaterialTensorPullback,Matrix.of_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [original_Hamilton_decoded_output_metric_symmetric (k (Φ q)) b a]
  ring

#print axioms original_Hamilton_preweighted_eleven_inverse_jointly_tame
#print axioms original_eleven_target_native_pullback_symmetric
end SAQG.Sections.Gravity.Hamilton09

