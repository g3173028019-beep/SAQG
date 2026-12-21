import Gravity.Section09HamiltonPreparedTuple

/-! Joint smooth tame assembly of the actual prepared material,
metric and mark tuple. All external rules are the existing general
linear routing, composition, jet, and fixed-multiplier rules. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

variable {E F A J M P : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup P] [Module ℝ P] [UniformSpace P]

theorem original_prepared_periodic_inverse_inputs_tame
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (U : Set E) (openU : IsOpen U)
    (uSmall : ∀ x∈U,commonPackedAxialState S A₀ x∈packedAxialSmallSet A₀)
    (state : StandardLinearTorusPairRoute S T S)
    (req : StandardLinearTorusPairRoute S T T)
    (axis : StandardLinearTorusRoute S A₀)
    (standardInv : StandardDeckInversion A₀)
    (chainAxis : StandardTameChain (productGrade S.grade T.grade) S.grade A₀.grade)
    (chainInv : StandardTameChain (productGrade S.grade T.grade) A₀.grade A₀.grade)
    (out : StandardTamePair (productGrade S.grade T.grade) T.grade A₀.grade) :
    SmoothTameOn (productGrade S.grade T.grade) (productGrade T.grade A₀.grade) (U×ˢuniv)
      (fun z : E×F=>(z.2,packedActualAxialInverse A₀ (commonPackedAxialState S A₀ z.1))) := by
  let W : Set (E×F) := U×ˢuniv
  have oW : IsOpen W := openU.prod isOpen_univ
  have sT := state W Prod.fst
    (LinearMap.fst ℝ (PackedSectionSlot→ℝ) (HamiltonPhysicalRow→ℝ)) oW
    (fun _ _ _=>rfl)
  have rT := req W Prod.snd
    (LinearMap.snd ℝ (PackedSectionSlot→ℝ) (HamiltonPhysicalRow→ℝ)) oW
    (fun _ _ _=>rfl)
  have aT := axis U (commonPackedAxialState S A₀) packedForwardAxisRead openU
    (fun x _ q=>congrFun (periodicLinearRouteOf_exact S A₀ packedForwardAxisRead x) q)
  have axisT := chainAxis W U Prod.fst (commonPackedAxialState S A₀) oW openU
    (fun z hz=>hz.1) sT aT
  have invT := chainInv W (packedAxialSmallSet A₀)
    (commonPackedAxialState S A₀ ∘ Prod.fst) (packedActualAxialInverse A₀) oW
    (original_packed_axial_small_set_open A₀) (fun z hz=>uSmall z.1 hz.1)
    axisT (original_packed_axial_inverse_tame A₀ standardInv)
  exact out W _ _ oW rT invT

theorem original_actual_periodic_prepared_donor_tuple_jointly_tame
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (w : PhysicalTargetWeight) (U : Set E) (openU : IsOpen U)
    (inputs : SmoothTameOn (productGrade S.grade T.grade) (productGrade T.grade A₀.grade) (U×ˢuniv)
      (fun z : E×F=>(z.2,packedActualAxialInverse A₀ (commonPackedAxialState S A₀ z.1))))
    (fixed : StandardFixedElevenTargetMultiplication S.graded T)
    (projectInverse : StandardLinearTorusPairRoute T A₀ A₀)
    (jet : StandardPeriodicFirstJet A₀ J₀) (deck : StandardDeckComposition T A₀)
    (before : StandardTameChain (productGrade T.grade A₀.grade) A₀.grade J₀.grade)
    (pair : StandardTamePair (productGrade T.grade A₀.grade) J₀.grade T.grade)
    (after : StandardTameChain (productGrade T.grade A₀.grade) (productGrade J₀.grade T.grade) M₀.grade)
    (contract : StandardGlobalFiniteSuperposition J₀ T M₀)
    (matMark : StandardLinearTorusPairRoute S T P₀)
    (metricRoute : StandardLinearTorusRoute M₀ P₀)
    (chainMetric : StandardTameChain (productGrade S.grade T.grade) (productGrade T.grade A₀.grade) M₀.grade)
    (chainPack : StandardTameChain (productGrade S.grade T.grade) M₀.grade P₀.grade)
    (chainWeight : StandardTameChain (productGrade S.grade T.grade) (productGrade S.grade T.grade) P₀.grade) :
    SmoothTameOn (productGrade S.grade T.grade) P₀.grade (U×ˢuniv)
      (actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ w) := by
  let W : Set (E×F) := U×ˢuniv
  have oW : IsOpen W := openU.prod isOpen_univ
  let g := fun z : E×F=>(z.2,packedActualAxialInverse A₀ (commonPackedAxialState S A₀ z.1))
  let wgt := fun z : E×F=>(z.1,physicalTargetMultiplier T w z.2)
  have Wt : SmoothTameOn (productGrade S.grade T.grade) (productGrade S.grade T.grade) W wgt :=
    fixed U w openU
  have Wm : MapsTo wgt W W := fun z hz=>⟨hz.1,mem_univ _⟩
  have iT := projectInverse univ Prod.snd
    (LinearMap.snd ℝ (HamiltonPhysicalRow→ℝ) (Fin 4→ℝ)) isOpen_univ (fun _ _ _=>rfl)
  have mt : SmoothTameOn (productGrade T.grade A₀.grade) M₀.grade univ
      (periodicPreparedInverseMetric A₀ T J₀ M₀) :=
    original_prepared_inverse_metric_rows_jointly_tame A₀ T J₀ M₀ univ isOpen_univ
      jet deck iT before pair after contract
  have qt := chainMetric W univ g (periodicPreparedInverseMetric A₀ T J₀ M₀)
    oW isOpen_univ (mapsTo_univ _ _) inputs mt
  have rt := metricRoute univ (periodicLinearRouteOf M₀ P₀ preparedMetricRoute)
    preparedMetricRoute isOpen_univ
    (fun x _ q=>congrFun (periodicLinearRouteOf_exact M₀ P₀ preparedMetricRoute x) q)
  have packedMetric := chainPack W univ _ _ oW isOpen_univ (mapsTo_univ _ _) qt rt
  have packedUnmoved := matMark W (periodicPreparedMaterialMark S T P₀) preparedMaterialMarkRoute
    oW (fun z _ q=>periodicPreparedMaterialMark_exact S T P₀ z q)
  let : IsTopologicalAddGroup P := P₀.graded.topologicalAdd
  have mono (z : E×F) : Monotone (fun n=>productGrade S.grade T.grade n z) :=
    fun i j hij=>add_le_add (S.graded.increasing hij z.1) (T.graded.increasing hij z.2)
  have sum := smoothTameOn_actual_sum_pair (productGrade S.grade T.grade) P₀.graded.seminorms
    mono W packedUnmoved packedMetric
  exact chainWeight W W wgt _ oW oW Wm Wt sum

#print axioms original_prepared_periodic_inverse_inputs_tame
#print axioms original_actual_periodic_prepared_donor_tuple_jointly_tame
end SAQG.Sections.Gravity.Hamilton09
