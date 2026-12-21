import Gravity.Section08ActualNormalizedMetricTransfer
import Gravity.ReggeDefectScale

/-! A uniform true second spatial jet for compact smooth families.
The manuscript affine remainder is obtained from the same field's
bounded derivative drift on the physical-scale convex patch. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar GeodesicBVP
open scoped Topology ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 620

theorem actual_compact_parameters_scalar_spatial_second_jet
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P×Coord→ℝ) (C : ContDiff ℝ 2 F) (K : Set P) (hK : IsCompact K) (r : ℝ) :
    ∃ M≥0,∀ p∈K,∀ x∈closedBall (0:Coord) r,
      ‖fderiv ℝ (fderiv ℝ (fun z=>F (p,z))) x‖≤M := by
  let L : Coord→L[ℝ] P×Coord := ContinuousLinearMap.inr ℝ P Coord
  have dx (p : P) (x : Coord) : HasFDerivAt (fun z : Coord=>(p,z)) L x := by
    have H := (L.hasFDerivAt (x:=x)).const_add (p,0)
    simpa [L,Prod.mk_add_mk] using H
  have F₁ : ContDiff ℝ 1 (fderiv ℝ F) := C.fderiv_right (by norm_num)
  have F₂c : Continuous (iteratedFDeriv ℝ 2 F) := C.continuous_iteratedFDeriv (by norm_num)
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_closedBall (0:Coord) r)).bddAbove_image F₂c.norm.continuousOn
  let Lpre : (P×Coord→L[ℝ]ℝ)→L[ℝ](Coord→L[ℝ]ℝ) :=
    (ContinuousLinearMap.compL ℝ Coord (P×Coord) ℝ).flip L
  have normL : ‖L‖≤1 := ContinuousLinearMap.norm_inr_le_one ℝ P Coord
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro p hp x hx
  have D (z : Coord) : fderiv ℝ (fun z=>F (p,z)) z=Lpre (fderiv ℝ F (p,z)) :=
    ((C.differentiable (by norm_num) (p,z)).hasFDerivAt.comp z (dx p z)).fderiv
  have Q := (F₁.differentiable (by norm_num) (p,x)).hasFDerivAt.comp x (dx p x)
  have JJ := Lpre.hasFDerivAt.comp x Q
  rw [funext D]
  change ‖fderiv ℝ (Lpre ∘ fderiv ℝ F ∘ Prod.mk p) x‖≤max B 0
  rw [JJ.fderiv]
  have hb : ‖fderiv ℝ (fderiv ℝ F) (p,x)‖≤B := by
    rw [←norm_iteratedFDeriv_one (𝕜:=ℝ),norm_iteratedFDeriv_fderiv]
    exact hB (mem_image_of_mem _ (show (p,x)∈K×ˢclosedBall (0:Coord) r from ⟨hp,hx⟩))
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖fderiv ℝ (fderiv ℝ F) (p,x) (L u) (L v)‖≤_
  have lu (z : Coord) : ‖L z‖≤‖z‖ := (L.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right normL (norm_nonneg _)).trans_eq (one_mul _))
  have ev : ‖fderiv ℝ (fderiv ℝ F) (p,x) (L u)‖≤max B 0*‖u‖ := by
    exact ((fderiv ℝ (fderiv ℝ F) (p,x)).le_opNorm _).trans
      (mul_le_mul (hb.trans (le_max_left _ _)) (lu u) (norm_nonneg _) (le_max_right _ _))
  exact (((fderiv ℝ (fderiv ℝ F) (p,x) (L u)).le_opNorm _).trans
    (mul_le_mul ev (lu v) (norm_nonneg _) (by positivity)))

theorem actual_real_component_spatial_jet_drift
    (F : Coord→ℝ) (C : ContDiff ℝ 2 F) {V : Set Coord} (cv : Convex ℝ V)
    (D : ℝ) (H : ∀ x∈V,‖fderiv ℝ (fderiv ℝ F) x‖≤D)
    {x y : Coord} (hx : x∈V) (hy : y∈V) :
    ‖fderiv ℝ F y-fderiv ℝ F x‖≤D*‖y-x‖ :=
  cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(C.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) z) H hx hy

theorem actual_edgeMetric_affine_remainder_of_jet_drift
    (g : Coord→EdgeMetric Coord) (C : ContDiff ℝ 1 g) (V : Set Coord) (cv : Convex ℝ V)
    (D : ℝ) (hD : 0≤D)
    (drift : ∀ i j : Fin 4,∀ x∈V,∀ y∈V,
      ‖fderiv ℝ (fun z=>g z (axis i) (axis j)) y-fderiv ℝ (fun z=>g z (axis i) (axis j)) x‖≤D*‖y-x‖) :
    ∀ x∈V,∀ y∈V,‖affineTaylorResidual g x y‖≤(16*D)*‖y-x‖^2 := by
  intro x hx y hy
  apply (actual_edgeMetric_le_of_all_coordinate_entries _ (D*‖y-x‖^2) (by positivity) ?_).trans_eq
  · ring
  · intro i j
    let S := segment ℝ x y
    have sV : S⊆V := cv.segment_subset hx hy
    have Hb (z : Coord) (hz : z∈S) : ‖z-x‖≤‖y-x‖ := by
      obtain ⟨a,b,ha,hb,hab,e⟩ := hz
      rw [←e,show a • x+b • y-x=b • (y-x) by rw [show a=1-b by linarith only [hab],sub_smul,one_smul,smul_sub]; abel,
        norm_smul,Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hab,ha])
    let R := fun z=>affineTaylorResidual g x z (axis i) (axis j)
    have d (z : Coord) : HasFDerivAt R
      (fderiv ℝ (fun u=>g u (axis i) (axis j)) z-fderiv ℝ (fun u=>g u (axis i) (axis j)) x) z :=
      affineTaylorResidual_component_fderiv g x z _ _ (C.differentiable (by norm_num) _) (C.differentiable (by norm_num) _)
    have L := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (fun z _=>(d z).differentiableAt)
      (C:=D*‖y-x‖) (fun z hz=>by rw [(d z).fderiv]; exact (drift i j x hx z (sV hz)).trans (mul_le_mul_of_nonneg_left (Hb z hz) hD))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    have zero : R x=0 := by change affineTaylorResidual g x x _ _=0; rw [affineTaylorResidual_zero]; rfl
    rw [zero,sub_zero,Real.norm_eq_abs] at L
    exact L.trans_eq (by ring)

#print axioms actual_compact_parameters_scalar_spatial_second_jet
#print axioms actual_real_component_spatial_jet_drift
#print axioms actual_edgeMetric_affine_remainder_of_jet_drift
end
end SAQG.Sections.Gravity.ReggeInterpolation
