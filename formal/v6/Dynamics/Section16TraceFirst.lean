import Dynamics.LoadedBranchChart

/-! Direct first derivative of the actual finite spectral trace for any
differentiable scalar profile, on the physically visible distinct port.
At zero it is the right derivative. No eigenbasis differentiability is
assumed; the actual projector weight comes from the secular chart. -/
namespace SAQG.Full.Dynamics.Section16TraceFirst
open Filter Set SAQG.Quantum
open LoadedBranches LoadedSecular LoadedBranchChart
open scoped Topology
noncomputable section
set_option maxHeartbeats 675000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceReadout (S : SpectralPort ι) (φ : ℝ→ℝ) (c : ℝ) : ℝ :=
  if hc : 0≤c then ∑ j, φ ((loadedPort S c hc).mass j) else 0

theorem actual_trace_first (S : SpectralPort ι) (hv : ∀ j, 0<S.w j)
    (hd : Function.Injective (baseGap S)) (φ φ₁ : ℝ→ℝ)
    (c : ℝ) (hc : 0≤c)
    (hφ : ∀ j, HasDerivAt φ (φ₁ (branch S hv hd j c)) (branch S hv hd j c)) :
    HasDerivWithinAt (traceReadout S φ)
      (∑ j, projector S hv hd j c*φ₁ (branch S hv hd j c)) (Ici 0) c := by
  have hJ (j : ι) : HasDerivWithinAt (fun t=>φ (branch S hv hd j t))
      (projector S hv hd j c*φ₁ (branch S hv hd j c)) (Ici 0) c := by
    obtain ⟨f,_,he,hD⟩ := physical_branch_local_chart S hv hd j c hc
    have hB : HasDerivWithinAt (branch S hv hd j) (projector S hv hd j c) (Ici 0) c :=
      hD.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he.symm hc
    change HasDerivWithinAt (φ ∘ branch S hv hd j)
      (projector S hv hd j c*φ₁ (branch S hv hd j c)) (Ici 0) c
    exact (hφ j).scomp_hasDerivWithinAt c hB
  have hS : HasDerivWithinAt (fun t=>∑ j, φ (branch S hv hd j t))
      (∑ j, projector S hv hd j c*φ₁ (branch S hv hd j c)) (Ici 0) c :=
    HasDerivWithinAt.fun_sum (fun j _=>hJ j)
  apply hS.congr
  · intro t ht
    have hT : 0≤t := ht
    unfold traceReadout
    rw [dite_eq_left hT]
    simp_rw [branch_eq S hv hd _ hT]
    exact (Equiv.sum_comp (physicalLabels S hv hd t) (fun j=>φ ((loadedPort S t hT).mass j))).symm
  · unfold traceReadout
    rw [dite_eq_left hc]
    simp_rw [branch_eq S hv hd _ hc]
    exact (Equiv.sum_comp (physicalLabels S hv hd c) (fun j=>φ ((loadedPort S c hc).mass j))).symm

#print axioms actual_trace_first
end
end SAQG.Full.Dynamics.Section16TraceFirst
