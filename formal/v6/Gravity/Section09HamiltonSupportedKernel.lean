import Gravity.Section09HamiltonPhysicalTarget
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Extend a genuine finite forward kernel only over a compact range of
active, current metric and mark jets. Exterior entries need neither
native regularity nor any inverse. This extension is an auxiliary
coefficient cutoff, not a reweighting of solved native corrections. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.Hamilton09

section Finite
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [FiniteDimensional ℝ A] in
theorem original_supported_finite_kernel_smooth (O : Set A) (hO : IsOpen O)
    (F : A → B) (hF : ContDiffOn ℝ ∞ F O)
    (mask : A → ℝ) (hmask : ContDiff ℝ ∞ mask) (inside : tsupport mask ⊆ O) :
    ContDiff ℝ ∞ (fun a => mask a • F a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro a
  by_cases ha : a∈tsupport mask
  · exact hmask.contDiffAt.smul (hF.contDiffAt (hO.mem_nhds (inside ha)))
  · have zero : mask =ᶠ[𝓝 a] (fun _=>0) := notMem_tsupport_iff_eventuallyEq.mp ha
    have e : (fun b => mask b • F b) =ᶠ[𝓝 a] (fun _=> (0:B)) :=
      zero.mono (fun b hb => by simp only [hb,zero_smul])
    exact contDiffAt_const.congr_of_eventuallyEq e

theorem original_finite_kernel_extension_at_active_compact_range
    (O K : Set A) (hO : IsOpen O) (hK : IsCompact K) (inO : K⊆O)
    (F : A→B) (hF : ContDiffOn ℝ ∞ F O) :
    ∃ Fext : A→B, ContDiff ℝ ∞ Fext ∧ EqOn Fext F K := by
  let : ProperSpace A := FiniteDimensional.proper_real A
  let : LocallyCompactSpace A := locallyCompact_of_proper
  obtain ⟨J,hJ,KJ,JO⟩ := exists_compact_between hK hO inO
  obtain ⟨b,hb,_,bSupport,bOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=(⊤ : ℕ∞)) isOpen_interior hK.isClosed KJ
  have supportInside : tsupport b⊆O := by
    rw [tsupport,bSupport]
    exact (closure_minimal interior_subset hJ.isClosed).trans JO
  refine ⟨fun a => b a • F a, original_supported_finite_kernel_smooth O hO F hF b hb supportInside, ?_⟩
  intro a ha
  simp only [(bOne a).mp ha,one_smul]

/-- The extension touches no physical output on the support of χ.
There is no native-domain constraint on inactive input tables. -/
theorem original_filled_kernel_using_active_compact_extension
    {Q : Type*} (O K : Set A) (hO : IsOpen O) (hK : IsCompact K) (inO : K⊆O)
    (F : A→B) (hF : ContDiffOn ℝ ∞ F O) (table : Q→A)
    (χ : Q→ℝ) (ext : Q→B) (active : ∀ q,χ q≠0→table q∈K) :
    ∃ Fext : A→B, ContDiff ℝ ∞ Fext ∧
      ∀ q,filledOutput χ (Fext ∘ table) ext q=filledOutput χ (F ∘ table) ext q := by
  obtain ⟨Fext,sc,read⟩ := original_finite_kernel_extension_at_active_compact_range O K hO hK inO F hF
  refine ⟨Fext,sc,?_⟩
  intro q
  by_cases h : χ q=0
  · simp [filledOutput,h]
  · simp [filledOutput,read (active q h)]

end Finite
#print axioms original_finite_kernel_extension_at_active_compact_range
#print axioms original_filled_kernel_using_active_compact_extension
end SAQG.Sections.Gravity.Hamilton09
