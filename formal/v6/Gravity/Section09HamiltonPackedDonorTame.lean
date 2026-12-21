import Gravity.Section09HamiltonPackedDonorMoved

/-! Named standard calculus applied to the actual packed donor, with
the finite prepared-jet kernel obligation separated from deck movement
and routing. No whole smooth-tame right-inverse family is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E F Z A : Type*} [Fintype I]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]

theorem original_actual_packed_donor_tame_from_prepared_finite_kernel
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (Pre : RealTorusCinf I Z) (Ax : RealTorusCinf (Fin 4) A)
    (U : Set E) (openU : IsOpen U) (D : E→ValidPackedDonor)
    (p : ℕ→E×F→ℝ) (hp : p=productGrade S.grade T.grade)
    (V : Set Z) (openV : IsOpen V) (prep : E×F→Z)
    (prepIn : MapsTo prep (U ×ˢ univ) V)
    (prepTame : SmoothTameOn p Pre.grade (U ×ˢ univ) prep)
    (r : ℕ) (fixedLaw : Z→E) (feature : RightFiniteJetCoefficient Pre S r V fixedLaw)
    (finiteTame : StandardRightFiniteJetTame Pre S)
    (fixRead : ∀ z∈U ×ˢ (univ : Set F),∀ x,
      S.read (fixedLaw (prep z)) x=(D z.1).fixedRaw T z.2 x)
    (psi : E×F→A) (psiTame : SmoothTameOn p Ax.grade (U ×ˢ univ) psi)
    (psiRead : ∀ z∈U ×ˢ (univ : Set F),∀ x,actualDeckAdvance Ax (psi z) x=(D z.1).Ψ x)
    (move : E×A→E) (standardMove : StandardDeckComposition S Ax)
    (moveRead : ∀ z : E×A,∀ x,S.read (move z) x=S.read z.1 (actualDeckAdvance Ax z.2 x))
    (post : E×E→E) (standardRoute : StandardLinearTorusPairRoute S S S)
    (postRead : ∀ z : E×E,∀ x,S.read (post z) x=packedMovedRouting (S.read z.1 x,S.read z.2 x))
    (fixedChain : StandardTameChain p Pre.grade S.grade)
    (movePair : StandardTamePair p S.grade Ax.grade)
    (moveChain : StandardTameChain p (productGrade S.grade Ax.grade) S.grade)
    (outPair : StandardTamePair p S.grade S.grade)
    (outChain : StandardTameChain p (productGrade S.grade S.grade) S.grade) :
    SmoothTameOn (productGrade S.grade T.grade) S.grade (U ×ˢ univ)
      (fun z : E×F=>(D z.1).correction S T z.2) := by
  let O : Set (E×F) := U ×ˢ univ
  have oO : IsOpen O := openU.prod isOpen_univ
  let fixed := fixedLaw ∘ prep
  let moved := move ∘ (fun z=>(fixed z,psi z))
  have ft := fixedChain O V prep fixedLaw oO openV prepIn prepTame
    (finiteTame r V fixedLaw openV feature)
  have mt := moveChain O univ (fun z=>(fixed z,psi z)) move oO isOpen_univ (mapsTo_univ _ _)
    (movePair O fixed psi oO ft psiTame) (standardMove univ move isOpen_univ (fun z _=>moveRead z))
  have ot := outChain O univ (fun z=>(fixed z,moved z)) post oO isOpen_univ (mapsTo_univ _ _)
    (outPair O fixed moved oO ft mt)
    (standardRoute univ post packedMovedRouting isOpen_univ (fun z _=>postRead z))
  rw [←hp]
  apply smoothTameOn_congrOn _ _ _ _ ot
  intro z hz
  apply S.separate
  funext x
  change S.read (post (fixed z,moved z)) x=S.read ((D z.1).correction S T z.2) x
  rw [postRead,(D z.1).original_actual_packed_donor_correction]
  change packedMovedRouting
      (S.read (fixedLaw (prep z)) x,S.read (move (fixedLaw (prep z),psi z)) x) = (D z.1).raw T z.2 x
  rw [moveRead,psiRead z hz,fixRead z hz,fixRead z hz]
  symm
  exact (D z.1).original_periodized_actual_donor_fixed_and_moved_split T z.2 x
    (fun y j=>by
      rw [←psiRead z hz (y+torusLattice j),←psiRead z hz y,original_actual_deck_advance_equivariant])

#print axioms original_actual_packed_donor_tame_from_prepared_finite_kernel
end SAQG.Sections.Gravity.Hamilton09

