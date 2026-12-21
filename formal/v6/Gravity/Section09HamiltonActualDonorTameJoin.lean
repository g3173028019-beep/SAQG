import Gravity.Section09HamiltonPackedDonorTame
import Gravity.Section09HamiltonPackedAxialNormalization
import Gravity.Section09HamiltonPeriodicRightReadback

/-! Run the existing joint tame theorem on the literal packed axial
state and the actual moved/routed sections. No new choice of the
coordinate map, moved field, or postprocessor is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set
open scoped ContDiff Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {I E F Z A : Type*} [Fintype I]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup Z] [Module ℝ Z] [UniformSpace Z]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]

theorem original_tame_packed_donor_of_verified_periodic_feature
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (Pre : RealTorusCinf I Z) (Ax : RealTorusCinf (Fin 4) A)
    (U : Set E) (oU : IsOpen U) (D : E→ValidPackedDonor)
    (prep : E×F→Z) (prepTame : SmoothTameOn (productGrade S.grade T.grade)
      Pre.grade (U×ˢuniv) prep)
    (n : ℕ) (law : Z→E) (feature : RightFiniteJetCoefficient Pre S n univ law)
    (fixRead : ∀ z∈U×ˢ(univ : Set F),∀ x,S.read (law (prep z)) x=(D z.1).fixedRaw T z.2 x)
    (psiRead : ∀ a∈U, (D a).Ψ=commonPackedAxialAdvance S Ax a)
    (finiteTame : StandardRightFiniteJetTame Pre S)
    (axisRoute : StandardLinearTorusPairRoute S T Ax)
    (deckCompose : StandardDeckComposition S Ax)
    (outRoute : StandardLinearTorusPairRoute S S S)
    (fixedChain : StandardTameChain (productGrade S.grade T.grade) Pre.grade S.grade)
    (movePair : StandardTamePair (productGrade S.grade T.grade) S.grade Ax.grade)
    (moveChain : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade Ax.grade) S.grade)
    (outPair : StandardTamePair (productGrade S.grade T.grade) S.grade S.grade)
    (outChain : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade S.grade) S.grade) :
    SmoothTameOn (productGrade S.grade T.grade) S.grade (U×ˢuniv)
      (fun z : E×F=>(D z.1).correction S T z.2) := by
  let as := fun z : E×F=>commonPackedAxialState S Ax z.1
  let L := packedForwardAxisRead.comp
    (LinearMap.fst ℝ (PackedSectionSlot→ℝ) (HamiltonPhysicalRow→ℝ))
  have asT := axisRoute (U×ˢuniv) as L (oU.prod isOpen_univ) (fun z _ x=>
    congrFun (periodicLinearRouteOf_exact S Ax packedForwardAxisRead z.1) x)
  let move (z : E×A) := S.pack
    (fun x=>S.read z.1 (actualDeckAdvance Ax z.2 x))
    ((S.smooth z.1).comp (contDiff_id.add (Ax.smooth z.2)))
    (fun x j=>by rw [original_actual_deck_advance_equivariant,S.periodic])
  let route (z : E×E) := S.pack
    (fun x=>packedMovedRouting (S.read z.1 x,S.read z.2 x))
    (packedMovedRouting.toContinuousLinearMap.contDiff.comp ((S.smooth z.1).prodMk (S.smooth z.2)))
    (fun x k=>by rw [S.periodic,S.periodic])
  refine original_actual_packed_donor_tame_from_prepared_finite_kernel S T Pre Ax U oU D _ rfl
    univ isOpen_univ prep (mapsTo_univ _ _) prepTame n law feature finiteTame fixRead
    as asT ?_ move deckCompose ?_ route outRoute ?_ fixedChain movePair moveChain outPair outChain
  · intro z hz x
    rw [psiRead z.1 hz.1]
    rfl
  · intro z x
    exact congrFun (S.read_pack _ _ _) x
  · intro z x
    exact congrFun (S.read_pack _ _ _) x

#print axioms original_tame_packed_donor_of_verified_periodic_feature
end SAQG.Sections.Gravity.Hamilton09
