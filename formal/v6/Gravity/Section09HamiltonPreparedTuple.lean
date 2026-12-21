import Gravity.Section09HamiltonPeriodicPullbackTame
import Gravity.Section09HamiltonPackedAxialNormalization
import Gravity.Section09HamiltonSplitTame

/-! Actual common periodic prepared tuple: the seventeen packed
material displacements, the inverse-pulled full metric, and the
unretreated weighted mark. No raw immersed coordinates are packed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection

abbrev PreparedForcingRow := Option HamiltonMetricRows
abbrev PreparedPackedRow := HamiltonCoord ⊕ PreparedForcingRow

def preparedMaterialMarkRoute :
    ((PackedSectionSlot→ℝ)×(HamiltonPhysicalRow→ℝ))→ₗ[ℝ](PreparedPackedRow→ℝ) where
  toFun z
    | .inl i => z.1 (.inl (.inl i))
    | .inr none => z.2 none
    | .inr (some _) => 0
  map_add' a b := by
    funext r
    rcases r with (i|j)
    · rfl
    · cases j <;> simp
  map_smul' a b := by
    funext r
    rcases r with (i|j)
    · rfl
    · cases j <;> simp

def preparedMetricRoute : (HamiltonMetricRows→ℝ)→ₗ[ℝ](PreparedPackedRow→ℝ) where
  toFun z
    | .inr (some i) => z i
    | _ => 0
  map_add' a b := by
    funext r
    rcases r with (i|j)
    · simp
    · cases j <;> simp
  map_smul' a b := by
    funext r
    rcases r with (i|j)
    · simp
    · cases j <;> simp

variable {E F A J M P : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup P] [Module ℝ P] [UniformSpace P]

def periodicPreparedMaterialMark
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (P₀ : RealTorusCinf PreparedPackedRow P) (z : E×F) : P :=
  P₀.pack (fun q=>preparedMaterialMarkRoute (S.read z.1 q,T.read z.2 q))
    (preparedMaterialMarkRoute.toContinuousLinearMap.contDiff.comp
      ((S.smooth z.1).prodMk (T.smooth z.2)))
    (fun q l=>by rw [S.periodic,T.periodic])

theorem periodicPreparedMaterialMark_exact
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (P₀ : RealTorusCinf PreparedPackedRow P) (z : E×F) (q : TorusCover) :
    P₀.read (periodicPreparedMaterialMark S T P₀ z) q=
      preparedMaterialMarkRoute (S.read z.1 q,T.read z.2 q) :=
  congrFun (P₀.read_pack _ _ _) q

def periodicPreparedInverseMetric
    (A₀ : RealTorusCinf (Fin 4) A) (T : PhysicalTarget F)
    (J₀ : RealTorusCinf (JetSlot (Fin 4)) J) (M₀ : RealTorusCinf HamiltonMetricRows M)
    (z : F×A) : M :=
  periodicInverseMetricContraction J₀ T M₀
    (periodicFirstJetOf A₀ J₀ z.2,weightedRowsSample A₀ T z)

def actualPeriodicPreparedDonorTuple
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (w : PhysicalTargetWeight) (z : E×F) : P :=
  let k := physicalTargetMultiplier T w z.2
  let a := packedActualAxialInverse A₀ (commonPackedAxialState S A₀ z.1)
  periodicPreparedMaterialMark S T P₀ (z.1,k)+
    periodicLinearRouteOf M₀ P₀ preparedMetricRoute (periodicPreparedInverseMetric A₀ T J₀ M₀ (k,a))

theorem original_actual_periodic_prepared_tuple_material_metric_mark
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (w : PhysicalTargetWeight) (z : E×F) (q : TorusCover) :
    let b := actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ w z
    let a := packedActualAxialInverse A₀ (commonPackedAxialState S A₀ z.1)
    let y := actualDeckAdvance A₀ a q
    (∀ i,P₀.read b q (.inl i)=S.read z.1 q (.inl (.inl i))) ∧
    (∀ i,P₀.read b q (.inr (some i))=
      inverseMetricRowKernel (actualFirstJet (A₀.read a) q,w.value y • T.read z.2 y) i) ∧
    P₀.read b q (.inr none)=w.value q*T.read z.2 q none := by
  intro b a y
  have R : P₀.read b q =
      preparedMaterialMarkRoute (S.read z.1 q,T.read (physicalTargetMultiplier T w z.2) q)+
      preparedMetricRoute (inverseMetricRowKernel
        (actualFirstJet (A₀.read a) q,T.read (physicalTargetMultiplier T w z.2) y)) := by
    unfold b actualPeriodicPreparedDonorTuple
    rw [map_add]
    change P₀.read (periodicPreparedMaterialMark S T P₀ (z.1,physicalTargetMultiplier T w z.2)) q+
      P₀.read (periodicLinearRouteOf M₀ P₀ preparedMetricRoute
        (periodicPreparedInverseMetric A₀ T J₀ M₀ (physicalTargetMultiplier T w z.2,a))) q=_
    rw [periodicPreparedMaterialMark_exact,periodicLinearRouteOf_exact]
    unfold periodicPreparedInverseMetric
    dsimp only
    rw [periodicInverseMetricContraction_exact,periodicFirstJetOf_exact,weightedRowsSample_exact]
  have K (s : TorusCover) : T.read (physicalTargetMultiplier T w z.2) s=w.value s • T.read z.2 s := by
    funext i
    exact original_eleven_target_split_read T w z.2 s i
  rw [K q,K y] at R
  refine ⟨fun i=>?_,fun i=>?_,?_⟩
  · rw [R]
    exact add_zero _
  · rw [R]
    exact zero_add _
  · rw [R]
    exact add_zero _

#print axioms periodicPreparedMaterialMark_exact
#print axioms original_actual_periodic_prepared_tuple_material_metric_mark
end SAQG.Sections.Gravity.Hamilton09
