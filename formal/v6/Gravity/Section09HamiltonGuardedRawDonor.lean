import Gravity.Section09HamiltonValidCorrectionDomains
import Gravity.Section09HamiltonPhysicalDonorJointKernel

/-! The physical fourth-jet guard certifies the exact raw coefficient
domain of the compiled all-row joint donor. Neither a domain equality
nor a new inverse/denominator condition is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09.ValidPackedDonor
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]

theorem original_guarded_current_raw_donor_kernel (D : ValidPackedDonor)
    (C : PhysicalDonorKernelCharts D.L.p)
    (guard : MapsTo D.L.physicalFourthJet D.region
      (ringWholeProfileGuard D.L.p C.profile C.decoder C.mark))
    (T : PhysicalTarget F) :
    MapsTo (actualCorrectionDirectionalJet D.L.d C.order D.rawOutputState) D.region C.jointDomain ∧
    ∀ k q,q∈D.region→
      C.rawJointRead (actualCorrectionDirectionalJet D.L.d C.order D.rawOutputState q)
        (actualCorrectionDirectionalJet D.L.d C.order (D.nativeForceSlots T k) q)=D.nativeRawRead T k q := by
  obtain ⟨prof,dec,mark,_,_⟩ :=
    D.L.original_current_valid_site_registers_fixed_correction_domains D.valid guard
  have H (k : F) := D.original_donor_actual_raw_joint_kernel C prof dec mark T k
  exact ⟨(H 0).1,fun k q hq=>(H k).2 q hq⟩

#print axioms original_guarded_current_raw_donor_kernel
end SAQG.Sections.Gravity.Hamilton09.ValidPackedDonor
