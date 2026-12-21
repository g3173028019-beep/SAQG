import Gravity.Section09MovingCompactCollars
import Gravity.Section09WholeMovingPhysicalReferenceJoin
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.MaterialExtrinsic (skewTraceless)

def exactAnalyticReferenceTarget (p : ChartParameters) : Set MovingInput :=
  {x | AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) x}
def exactAnalyticReferenceMark (p : ChartParameters) : Set (MovingInput×MovingInput) :=
  {x | AnalyticAt ℝ (movingActualMark p) x}
theorem exact_analytic_reference_target_open (p : ChartParameters) :
    IsOpen (exactAnalyticReferenceTarget p) := by
  apply isOpen_iff_mem_nhds.mpr
  exact fun _ h=>AnalyticFieldAt.eventually h
theorem exact_analytic_reference_mark_open (p : ChartParameters) :
    IsOpen (exactAnalyticReferenceMark p) := by
  apply isOpen_iff_mem_nhds.mpr
  exact fun _ h=>(show AnalyticAt ℝ (movingActualMark p) _ from h).eventually_analyticAt
theorem exact_analytic_reference_target_smooth (p : ChartParameters) :
    SmoothPhysicalProfileChart p (exactAnalyticReferenceTarget p) := by
  intro x h
  have A : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) x := h
  exact ⟨fun i=>(A.lab i).contDiffAt.of_le le_top,A.compact.contDiffAt.of_le le_top,
    A.inverse.contDiffAt.of_le le_top⟩
theorem exact_analytic_reference_mark_smooth (p : ChartParameters) :
    ContDiffOn ℝ ∞ (movingActualMark p) (exactAnalyticReferenceMark p) := by
  intro x h
  exact (show AnalyticAt ℝ (movingActualMark p) x from h).contDiffAt.contDiffWithinAt

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem original_literal_ring_atoms_supply_same_reference_guard
    (L : Site H) {U K : Set H} (uO : IsOpen U) (inU : K⊆U)
    (X : ContDiffOn ℝ ∞ L.X U) (R : ContDiffOn ℝ ∞ L.R U)
    (phys : ∀ q∈U,∀ i,skewTraceless (L.R q i).2)
    (target : MapsTo L.X U (exactAnalyticReferenceTarget L.p))
    (mark : MapsTo (actualMovingMarkJet L.X (L.d 3)) U (exactAnalyticReferenceMark L.p))
    (strict : ∀ q∈K,L.Regular q) :
    ∃ O : Set H,IsOpen O ∧ K⊆O ∧ O⊆U ∧ L.Valid O ∧
      MapsTo L.physicalFourthJet O
        (ringWholeProfileGuard L.p (exactAnalyticReferenceTarget L.p)
          (exactAnalyticReferenceTarget L.p) (exactAnalyticReferenceMark L.p)) := by
  let O := U ∩ {q | L.Regular q}
  have hD (q : H) (hq : q∈U) : L.Domain q := by
    have m : AnalyticAt ℝ (movingActualMark L.p) (actualMovingMarkJet L.X (L.d 3) q) := mark hq
    exact ⟨(X q hq).contDiffAt (uO.mem_nhds hq),fun i=>
      ((contDiffOn_pi.mp R i) q hq).contDiffAt (uO.mem_nhds hq),phys q hq,target hq,
      m.contDiffAt.of_le le_top⟩
  have oO : IsOpen O := L.open_regular uO hD
  have im : MapsTo L.X O (exactAnalyticReferenceTarget L.p) := target.mono_left inter_subset_left
  have P : ActualMovingProfileRegion L.p L.X L.R L.d O (exactAnalyticReferenceTarget L.p) := by
    exact ⟨oO,X.mono inter_subset_left,R.mono inter_subset_left,im,
      fun _ q=>q.2.gram,fun _ q=>q.2.nine,fun _ q=>q.2.cofactor,fun _ q=>q.2.curl⟩
  have G := original_actual_moving_reference_enters_whole_guard P
    (exact_analytic_reference_target_open L.p) (exact_analytic_reference_target_smooth L.p)
    (exact_analytic_reference_mark_open L.p) im (exact_analytic_reference_mark_smooth L.p)
    (mark.mono_left inter_subset_left) (fun _ q=>q.2.decoder) (fun _ q=>q.2.axial)
  exact ⟨O,oO,fun q hq=>⟨inU hq,strict q hq⟩,inter_subset_left,⟨oO,fun q hq=>⟨hD q hq.1,hq.2⟩⟩,G⟩
#print axioms original_literal_ring_atoms_supply_same_reference_guard

theorem original_literal_ring_atoms_supply_same_reference_compact_collar
    [LocallyCompactSpace H]
    (L : Site H) {U S : Set H} (uO : IsOpen U) (sC : IsCompact S) (inU : S⊆U)
    (X : ContDiffOn ℝ ∞ L.X U) (R : ContDiffOn ℝ ∞ L.R U)
    (phys : ∀ q∈U,∀ i,skewTraceless (L.R q i).2)
    (target : MapsTo L.X U (exactAnalyticReferenceTarget L.p))
    (mark : MapsTo (actualMovingMarkJet L.X (L.d 3)) U (exactAnalyticReferenceMark L.p))
    (strict : ∀ q∈S,L.Regular q) :
    ∃ O K : Set H,IsOpen O ∧ IsCompact K ∧ S⊆interior K ∧ K⊆O ∧ O⊆U ∧ L.Valid O ∧
      MapsTo L.physicalFourthJet K
        (ringWholeProfileGuard L.p (exactAnalyticReferenceTarget L.p)
          (exactAnalyticReferenceTarget L.p) (exactAnalyticReferenceMark L.p)) := by
  obtain ⟨O,oO,so,ou,valid,guard⟩ :=
    original_literal_ring_atoms_supply_same_reference_guard L uO inU X R phys target mark strict
  obtain ⟨K,kC,si,ko⟩ := exists_compact_between sC oO so
  exact ⟨O,K,oO,kC,si,ko,ou,valid,guard.mono_left ko⟩
#print axioms original_literal_ring_atoms_supply_same_reference_compact_collar

end SAQG.Sections.Gravity.MaterialGramConnection.Moving9.Site
