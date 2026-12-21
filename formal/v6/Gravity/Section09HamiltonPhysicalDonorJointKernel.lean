import Gravity.Section09HamiltonLinearJetTable
import Gravity.Section09HamiltonPackedDonorKernel
import Gravity.Section09ActualCorrectionOutputLayout
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Actual joint finite kernel for all material and axial rows of
the packed donor, as a smooth function of the registered physical
state jets into a linear operator on the prepared forcing jets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set Filter Matrix
open scoped Topology ContDiff BigOperators Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Quantum.CompactReference
open FixedCorrectionLayout

abbrev RawNativeDonorRow := HamiltonCoord ⊕ Fin 4
abbrev NativePreparedSlot := Option (Fin 4×Fin 4)
abbrev NativePreparedJet (r : ℕ) := CorrectionJet (NativePreparedSlot→ℝ) r

structure PhysicalDonorKernelCharts (p : ChartParameters) where
  profile : Set MovingInput
  decoder : Set MovingInput
  mark : Set (MovingInput×MovingInput)
  profileOpen : IsOpen profile
  decoderOpen : IsOpen decoder
  markOpen : IsOpen mark
  chart : SmoothPhysicalProfileChart p profile
  analytic : ∀ q∈decoder,AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q
  markSmooth : ContDiffOn ℝ ∞ (movingActualMark p) mark

namespace PhysicalDonorKernelCharts

variable {p : ChartParameters}

def rowLayout (C : PhysicalDonorKernelCharts p) : RawNativeDonorRow→OriginalOutputLayout
  | .inl j=>commonOutputMaterialLayout p C.profile C.profileOpen C.chart
    C.decoder C.decoderOpen C.analytic C.mark C.markOpen C.markSmooth
    (((LinearMap.proj j).comp (packedMaterialLinear 0)).toContinuousLinearMap)
  | .inr i=>(commonOriginalAxialLayout p C.profile C.profileOpen C.chart
    C.decoder C.decoderOpen C.analytic C.mark C.markOpen C.markSmooth i).rebase outputProfileProjection

private theorem exists_common_order_bound (C : PhysicalDonorKernelCharts p) :
    ∃ r : ℕ,∀ j : RawNativeDonorRow,∀ t∈(C.rowLayout j).terms,t.r≤r ∧ t.word.length≤r := by
  classical
  let r := Finset.univ.sup (fun j : RawNativeDonorRow=>
    ((C.rowLayout j).terms.toFinset).sup (fun t=>max t.r t.word.length))
  refine ⟨r,?_⟩
  intro j t ht
  have H : max t.r t.word.length ≤ r :=
    (Finset.le_sup (f:=fun t=>max t.r t.word.length) (List.mem_toFinset.mpr ht)).trans
      (Finset.le_sup (f:=fun j : RawNativeDonorRow=>
        ((C.rowLayout j).terms.toFinset).sup (fun t=>max t.r t.word.length)) (Finset.mem_univ j))
  exact ⟨(le_max_left _ _).trans H,(le_max_right _ _).trans H⟩

/-- A genuine finite common order stored with its checked bound. Hiding
the witness prevents kernel conversion from enumerating the original
finite AST during any downstream type cast. -/
private opaque finiteOrderWitness (C : PhysicalDonorKernelCharts p) :
    {r : ℕ // ∀ j : RawNativeDonorRow,∀ t∈(C.rowLayout j).terms,t.r≤r ∧ t.word.length≤r} :=
  ⟨Classical.choose C.exists_common_order_bound, Classical.choose_spec C.exists_common_order_bound⟩

def order (C : PhysicalDonorKernelCharts p) : ℕ := (finiteOrderWitness C).1

theorem order_bounds (C : PhysicalDonorKernelCharts p) (j : RawNativeDonorRow)
    (t : FixedCorrectionLayout.Term OriginalCorrectionOutputState NativePreparedSlot)
    (ht : t∈(C.rowLayout j).terms) : t.r≤C.order ∧ t.word.length≤C.order :=
  (finiteOrderWitness C).2 j t ht

def rowKernel (C : PhysicalDonorKernelCharts p) (j : RawNativeDonorRow) :
    PreparedLinearKernel OriginalCorrectionOutputState NativePreparedSlot C.order :=
  linearTable C.order (C.rowLayout j).terms (C.order_bounds j)

def jointDomain (C : PhysicalDonorKernelCharts p) : Set (CorrectionJet OriginalCorrectionOutputState C.order) :=
  ⋂ j,(C.rowKernel j).stateDomain

theorem jointDomain_open (C : PhysicalDonorKernelCharts p) : IsOpen C.jointDomain :=
  isOpen_iInter_of_finite (fun j=>(C.rowKernel j).openDomain)

def rawJointRead (C : PhysicalDonorKernelCharts p) (x : CorrectionJet OriginalCorrectionOutputState C.order) :
    NativePreparedJet C.order→L[ℝ](RawNativeDonorRow→ℝ) :=
  ContinuousLinearMap.pi (fun j=>(C.rowKernel j).read x)

theorem rawJointRead_smooth (C : PhysicalDonorKernelCharts p) :
    ContDiffOn ℝ ∞ C.rawJointRead C.jointDomain := by
  apply (ContinuousLinearMap.piEquivL ℝ (NativePreparedJet C.order)
    (fun _ : RawNativeDonorRow=>ℝ)).contDiff.comp_contDiffOn
  exact contDiffOn_pi.mpr (fun j=>(C.rowKernel j).smooth.mono (iInter_subset _ j))
end PhysicalDonorKernelCharts

namespace ValidPackedDonor
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

def rawOutputState (D : ValidPackedDonor) (q : MovingInput) : OriginalCorrectionOutputState :=
  ((D.L.X q,D.L.R q),(0,(0,(1,1))))

def nativeRowExpr (D : ValidPackedDonor) : RawNativeDonorRow→NativeCorrectionExpr MovingInput
  | .inl j=>D.nativeMaterialRowExpr j
  | .inr i=>D.nativeAxialRowExpr i

def nativeForceSlots (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F)
    (q : MovingInput) (i : NativePreparedSlot) : ℝ :=
  actualMovingCorrectionSlots (D.H T k) (D.M T k) i q

def nativeRawRead (D : ValidPackedDonor) (T : PhysicalTarget F) (k : F) (q : MovingInput) :
    RawNativeDonorRow→ℝ
  | .inl j=>packedMaterialLinear 0 (D.W T k q) j
  | .inr i=>D.ξ T k q i

theorem original_donor_actual_raw_joint_kernel (D : ValidPackedDonor) (C : PhysicalDonorKernelCharts D.L.p)
    (prof : ActualMovingProfileRegion D.L.p D.L.X D.L.R D.L.d D.region C.profile)
    (dec : MapsTo D.L.X D.region (originalNativeDecoderSafe D.L.p C.decoder))
    (mark : MapsTo (actualMovingMarkJet D.L.X (D.L.d 3)) D.region C.mark)
    (T : PhysicalTarget F) (k : F) :
    MapsTo (actualCorrectionDirectionalJet D.L.d C.order D.rawOutputState) D.region C.jointDomain ∧
    ∀ q∈D.region,C.rawJointRead (actualCorrectionDirectionalJet D.L.d C.order D.rawOutputState q)
        (actualCorrectionDirectionalJet D.L.d C.order (D.nativeForceSlots T k) q)=D.nativeRawRead T k q := by
  have smState : ContDiffOn ℝ ∞ D.rawOutputState D.region :=
    (prof.X_smooth.prodMk prof.R_smooth).prodMk contDiffOn_const
  have smForce : ContDiffOn ℝ ∞ (D.nativeForceSlots T k) D.region := by
    apply contDiffOn_pi.mpr
    intro j
    cases j with
    | none => exact (D.Msmooth T k).contDiffOn
    | some ij => exact fun q _=>(D.Hsmooth T k q ij.1 ij.2).contDiffWithinAt
  have rank : ∀ q∈D.region,actualMovingMarkAxialDet D.L.p D.L.X D.L.d q≠0 :=
    fun q hq=>(D.valid.2 q hq).2.axial
  have scope : ∀ j,(C.rowLayout j).Matches D.L.d D.rawOutputState D.region (D.nativeRowExpr j) := by
    intro j
    cases j with
    | inl j =>
      exact original_actual_material_output_fixed_layout D.L.p C.profile C.profileOpen C.chart
        C.decoder C.decoderOpen C.analytic C.mark C.markOpen C.markSmooth
        (fun _=>0) (fun _=>0) (fun _=>1) (fun _=>1)
        prof dec mark rank contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const _
    | inr i =>
      exact FixedCorrectionLayout.matches_rebase outputProfileProjection D.L.d D.rawOutputState
        D.valid.1 smState (original_live_actual_axial_fixed_layout D.L.p C.profile C.profileOpen C.chart
          C.decoder C.decoderOpen C.analytic C.mark C.markOpen C.markSmooth prof dec mark rank i)
  have row (j : RawNativeDonorRow) :=
    original_linear_table_exact C.order D.L.d D.rawOutputState (D.nativeForceSlots T k)
      D.valid.1 smForce
      (original_fixed_layout_reads_expanded_source D.L.d D.rawOutputState D.valid.1 smState (scope j))
      (C.order_bounds j)
  refine ⟨fun q hq=>mem_iInter.mpr (fun j=>(row j).1 hq),?_⟩
  intro q hq
  funext j
  change (C.rowKernel j).read (actualCorrectionDirectionalJet D.L.d C.order D.rawOutputState q)
      (actualCorrectionDirectionalJet D.L.d C.order (D.nativeForceSlots T k) q) = _
  refine ((row j).2 q hq).trans ?_
  cases j with
  | inl j => exact (D.original_Hamilton_native_preweighted_finite_kernel T k q hq j 0).1.symm
  | inr i => exact (D.original_Hamilton_native_preweighted_finite_kernel T k q hq (.inl 0) i).2.1.symm

#print axioms PhysicalDonorKernelCharts.rawJointRead_smooth
#print axioms original_donor_actual_raw_joint_kernel
end ValidPackedDonor
end SAQG.Sections.Gravity.Hamilton09

