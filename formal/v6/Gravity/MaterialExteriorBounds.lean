import Gravity.MaterialExteriorCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Order.Compact

/-! Original §9, bounded margins and the actual smooth exterior cut.
A fixed-order estimate is not the smooth-tame family required by
Nash–Moser, and does not replace analytic local existence. -/
noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology ContDiff BigOperators
namespace SAQG.Sections.Gravity.MaterialExterior

def initialAngularPeriod : Set ℝ := Icc 0 (2*Real.pi)

theorem original_material_common_tube_margin
    (detReadout curlSq : LiftedTube→ℝ)
    (hD : Continuous detReadout) (hF : Continuous curlSq)
    (hD0 : ∀ y∈initialAngularPeriod, detReadout (0,y)≠0)
    (hF0 : ∀ y∈initialAngularPeriod, 0<curlSq (0,y)) :
    ∃ r c : ℝ, 0<r ∧ 0<c ∧
      ∀ p∈closedBall (0:Lateral) r ×ˢ initialAngularPeriod,
        c≤|detReadout p| ∧ c≤curlSq p := by
  let μ (p : LiftedTube) := min |detReadout p| (curlSq p)
  have hμ : Continuous μ := hD.abs.min hF
  let f (y : ℝ) := μ (0,y)
  have hf : Continuous f := hμ.comp (continuous_const.prodMk continuous_id)
  have hperiod : IsCompact initialAngularPeriod := isCompact_Icc
  have h0 : (0:ℝ)∈initialAngularPeriod := ⟨le_rfl,by positivity⟩
  obtain ⟨y,hy,hmin⟩ := hperiod.exists_isMinOn ⟨0,h0⟩ hf.continuousOn
  have hminpos : 0<f y := lt_min (abs_pos.mpr (hD0 y hy)) (hF0 y hy)
  let c := f y/2
  have hc : 0<c := by unfold c; positivity
  let O := {p : LiftedTube | c<μ p}
  have hO : IsOpen O := isOpen_lt continuous_const hμ
  have hBase : ({0}:Set Lateral) ×ˢ initialAngularPeriod⊆O := by
    intro p hp
    have hp0 : p.1=0 := hp.1
    have hmu : μ p=f p.2 := by change μ p=μ (0,p.2); rw [←hp0]
    have hh : f y≤μ p := (hmin hp.2).trans_eq hmu.symm
    exact (half_lt_self hminpos).trans_le hh
  obtain ⟨U,T,hU,_,h0U,hT,hUT⟩ := generalized_tube_lemma isCompact_singleton hperiod hO hBase
  have hm : (0:Lateral)∈U := h0U (by simp)
  obtain ⟨δ,hδ,hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hm)
  refine ⟨δ/2,c,by positivity,hc,?_⟩
  intro p hp
  have hb : p.1∈ball (0:Lateral) δ := hp.1.trans_lt (half_lt_self hδ)
  have hh : c<μ p := hUT ⟨hδU hb,hT hp.2⟩
  exact ⟨(hh.trans_le (min_le_left _ _)).le,(hh.trans_le (min_le_right _ _)).le⟩

section Smooth
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual outer cutoff extends a merely locally smooth displacement:
outside its support the product is identically zero on a neighborhood. -/
theorem original_material_cutoff_smooth_extension
    (η : ContDiffBump (0:Lateral)) (O : Set LiftedTube) (hO : IsOpen O)
    (u : LiftedTube→V) (hu : ContDiffOn ℝ ∞ u O)
    (hSupport : tsupport (materialLateralCutoff η)⊆O) :
    ContDiff ℝ ∞ (fun p=>materialLateralCutoff η p • u p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p∈tsupport (materialLateralCutoff η)
  · exact (material_lateral_cutoff_smooth η).contDiffAt.smul
      (hu.contDiffAt (hO.mem_nhds (hSupport hp)))
  · have hzero : materialLateralCutoff η =ᶠ[𝓝 p] (fun _=>0) :=
      notMem_tsupport_iff_eventuallyEq.mp hp
    have hh : (fun q=>materialLateralCutoff η q • u q) =ᶠ[𝓝 p] (fun _=>0) :=
      hzero.mono fun x hx=>by
        change materialLateralCutoff η x=0 at hx
        change (materialLateralCutoff η x) • u x=0
        rw [hx,zero_smul]
    exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const hh

theorem actual_material_fixed_order_coefficient_bound
    (f : LiftedTube→V) (hf : ContDiff ℝ ∞ f) (K : Set LiftedTube) (hK : IsCompact K)
    (n : ℕ) : ∃ B : ℝ, 0≤B ∧ ∀ p∈K, ‖iteratedFDeriv ℝ n f p‖≤B := by
  have hBound : Continuous (fun p=>‖iteratedFDeriv ℝ n f p‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨B,hB⟩ := (hK.image hBound).bddAbove
  exact ⟨max B 0,le_max_right _ _,fun p hp=>(hB ⟨p,hp,rfl⟩).trans (le_max_left _ _)⟩

/-- No derivative loss for the fixed cutoff; all orders up to n of the
lifted input can be controlled by one finite-order seminorm bound. -/
theorem original_material_cutoff_fixed_order_bound
    (η : ContDiffBump (0:Lateral)) (K : Set LiftedTube) (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : LiftedTube→V) (S : ℝ), ContDiff ℝ ∞ u →
      (∀ p∈K,∀ i≤n,‖iteratedFDeriv ℝ i u p‖≤S) →
      ∀ p∈K, ‖iteratedFDeriv ℝ n (fun q=>materialLateralCutoff η q • u q) p‖≤C*S := by
  let χ := materialLateralCutoff η
  have hχ : ContDiff ℝ ∞ χ := material_lateral_cutoff_smooth η
  choose B hB hBound using actual_material_fixed_order_coefficient_bound χ hχ K hK
  let C := ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*B i
  refine ⟨C,Finset.sum_nonneg (fun i _=>mul_nonneg (Nat.cast_nonneg _) (hB i)),?_⟩
  intro u S hu hS p hp
  have hNorm := norm_iteratedFDeriv_smul_le hχ hu p (n:=n) (by exact_mod_cast le_top)
  refine hNorm.trans ?_
  unfold C
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : (n.choose i:ℝ)*‖iteratedFDeriv ℝ i χ p‖≤(n.choose i:ℝ)*B i :=
    mul_le_mul_of_nonneg_left (hBound i p hp) (Nat.cast_nonneg _)
  exact mul_le_mul h1 (hS p hp (n-i) (Nat.sub_le ..)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hB i))

end Smooth

#print axioms original_material_common_tube_margin
#print axioms original_material_cutoff_smooth_extension
#print axioms actual_material_fixed_order_coefficient_bound
#print axioms original_material_cutoff_fixed_order_bound
end SAQG.Sections.Gravity.MaterialExterior
