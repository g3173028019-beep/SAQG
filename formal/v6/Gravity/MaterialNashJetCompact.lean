import Gravity.MaterialNashJetSuperposition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Local nonsingular finite-jet formulas may be cut off outside the
admissible compact range. No nonvanishing hypothesis is imposed there. -/
noncomputable section
open Set Function Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_compact_jet_smooth_extension (K U : Set E)
    (KC : IsCompact K) (UO : IsOpen U) (KU : K ⊆ U)
    (G : E→F) (HG : ContDiffOn ℝ ∞ G U) :
    ∃ V : Set E, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ G' : E→F, ContDiff ℝ ∞ G' ∧ Set.EqOn G' G V := by
  obtain ⟨r,r₀,hr⟩ := KC.exists_cthickening_subset_open UO KU
  let S := Metric.thickening r K
  let T := Metric.cthickening (r/2) K
  let V := Metric.thickening (r/2) K
  have S_U : closure S ⊆ U := (Metric.closure_thickening_subset_cthickening _ _).trans hr
  have TS : T ⊆ S := Metric.cthickening_subset_thickening' r₀ (by linarith) K
  obtain ⟨χ,Hχ,_,hχ,eχ⟩ := exists_contDiff_support_eq_eq_one_iff
    (n:=⊤) (Metric.isOpen_thickening (δ:=r) (E:=K)) Metric.isClosed_cthickening TS
  let G' : E→F := fun x=>χ x • G x
  have V₀ : 0 < r/2 := by positivity
  have VT : V ⊆ T := Metric.thickening_subset_cthickening _ _
  refine ⟨V,Metric.isOpen_thickening,Metric.self_subset_thickening V₀ _,
    VT.trans (TS.trans (subset_closure.trans S_U)),G',?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases H : x∈U
    · exact Hχ.contDiffAt.smul (HG.contDiffAt (UO.mem_nhds H))
    · have X : x∉closure S := fun hx=>H (S_U hx)
      have B : (closure S)ᶜ∈𝓝 x := isClosed_closure.isOpen_compl.mem_nhds X
      apply contDiffAt_const (c:=(0:F)) |>.congr_of_eventuallyEq
      filter_upwards [B] with y hy
      have HT : y∉support χ := fun h => hy (subset_closure (show y∈S from by simpa only [S,←hχ] using h))
      change χ y • G y=0
      rw [notMem_support.mp HT,zero_smul]
  · intro x hx
    change χ x • G x=G x
    rw [(eχ x).1 (VT hx),one_smul]

omit [FiniteDimensional ℝ E] in
theorem original_compact_jet_outer_uniform (G : E→F) (Gd : ContDiff ℝ ∞ G)
    (K : Set E) (KC : IsCompact K) (m : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ j≤m,∀ z∈K,‖iteratedFDeriv ℝ j G z‖≤A := by
  have B (j : ℕ) :
      ∃ A : ℝ, ∀ z∈K,‖iteratedFDeriv ℝ j G z‖≤A := by
    obtain ⟨a,ha⟩ := KC.bddAbove_image
      (Gd.continuous_iteratedFDeriv (m:=j) (by simp)).norm.continuousOn
    exact ⟨a,fun _ h=>ha ⟨_,h,rfl⟩⟩
  choose b hb using B
  let A : ℝ := ∑ j ∈ Finset.range (m+1),max 0 (b j)
  refine ⟨A,Finset.sum_nonneg (fun _ _=>le_max_left _ _),?_⟩
  intro j hj z hz
  exact (hb j z hz).trans ((le_max_right 0 (b j)).trans
    (Finset.single_le_sum (f:=fun l=>max 0 (b l)) (fun _ _=>le_max_left _ _)
      (Finset.mem_range.mpr (by omega))))

#print axioms original_compact_jet_smooth_extension
#print axioms original_compact_jet_outer_uniform
end SAQG.Sections.Gravity.MaterialNash
