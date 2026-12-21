import Gravity.Section08ActualPartialStarTaylor

/-! The literal linearized transition sum on a retained closed chart
star is O(a²), with no complete cochain elsewhere in the chart. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 1900000

variable {I : Type} [Fintype I] {P : PhysicalNormalPlane}

structure ActualIndexedLocalHingeScale (X : I→PlaneIncidence P) (c : Coord) (patch : Set Coord)
    (a C M N : ℝ) where
  scale_nonnegative : 0≤a
  shape_nonnegative : 0≤C
  normals_nonnegative : 0≤M
  conormals_nonnegative : 0≤N
  cell_scale : ∀ i,(X i).A.future.h≤a ∧ (X i).A.past.h≤a
  inverse_shape : ∀ i,‖((X i).A.future.frame.symm : Coord→L[ℝ] Coord)‖≤C ∧
    ‖((X i).A.past.frame.symm : Coord→L[ℝ] Coord)‖≤C
  anchor_in_ball : ∀ i,c∈closedBall (X i).A.future.base (X i).A.future.h ∧
    c∈closedBall (X i).A.past.base (X i).A.past.h
  ball_in_patch : ∀ i,closedBall (X i).A.future.base (X i).A.future.h⊆patch ∧
    closedBall (X i).A.past.base (X i).A.past.h⊆patch
  normal_bound : ∀ i,‖(X i).A.normal‖≤M
  conormal_bound : ∀ i,‖(X i).conormal‖≤N

theorem actual_indexed_partial_star_linear_defect_scale_two
    (X : I→PlaneIncidence P) (next : Equiv.Perm I)
    (sameCell : ∀ i,(X i).after=(X (next i)).before)
    (p : Coord→EdgeMetric Coord) (c : Coord) (patch : Set Coord) (a C M N κ : ℝ)
    (geom : ActualIndexedLocalHingeScale X c patch a C M N)
    (hκ : 0≤κ) (hD : Convex ℝ patch) (hp : Continuous p)
    (hRC : Continuous (affineTaylorResidual p c)) (hc : DifferentiableAt ℝ p c)
    (hd : ∀ x∈patch,DifferentiableAt ℝ p x)
    (hb : ∀ u v,∀ x∈patch,
      ‖fderiv ℝ (fun y=>p y u v) x-fderiv ℝ (fun y=>p y u v) c‖≤κ*a*‖u‖*‖v‖)
    (sym : ∀ x u v,p x u v=p x v u) :
    |-(∑ i : I,(X i).transition p)|≤(Fintype.card I:ℝ)*(48*κ*C^2*M*N)*a^2 := by
  let r := affineTaylorResidual p c
  have hsym := FlatDevelopedJet.metric_fderiv_symmetric p c hc sym
  have μ0 := indexed_transition_zero_of_vertex_strain X next (affineTaylorAt p c)
    (actualAffineVertexMove (p c) (fderiv ℝ p c) c) sameCell
    (fun S=>actual_affine_is_vertex_strain S (p c) (fderiv ℝ p c) c hsym)
  have eq : (∑ i : I,(X i).transition r)=∑ i : I,(X i).transition p := by
    unfold r affineTaylorResidual
    simp_rw [PlaneIncidence.transition_sub _ p _ hp (affineTaylorAt_continuous p c)]
    rw [Finset.sum_sub_distrib,μ0,sub_zero]
  rw [←eq,abs_neg]
  have hrL : metricLipschitzOn r patch (κ*a) :=
    affineTaylorResidual_lipschitz p c patch _ (mul_nonneg hκ geom.scale_nonnegative) hD hc hd hb
  have hrC : Continuous r := hRC
  have hrSym (x u v : Coord) : r x u v=r x v u := by
    change p x u v-(p c u v+fderiv ℝ p c (x-c) u v)=p x v u-(p c v u+fderiv ℝ p c (x-c) v u)
    rw [sym x u v,sym c u v,hsym (x-c) u v]
  have hr0 : r c=0 := affineTaylorResidual_zero p c
  have hk : 0≤κ*a := mul_nonneg hκ geom.scale_nonnegative
  have htest (i : I) : |(X i).transition r|≤(48*κ*C^2*M*N)*a^2 := by
    let u := (X i).A.normal
    let v := (X i).conormal
    let B := 48*κ*C^2*M*N*a^2
    have hm (S : AffineCell) (hs : S.h≤a) (hi : ‖(S.frame.symm : Coord →L[ℝ] Coord)‖≤C)
        (ha : c∈Metric.closedBall S.base S.h) (hr : Metric.closedBall S.base S.h⊆patch) :
        |interpBilinear S r u v|≤B := by
      have hE := interpolant_pointwise_error S r patch (κ*a) C hk geom.shape_nonnegative
        hi hrL hrC hrSym hr c ha u v
      rw [hr0] at hE
      change |interpolant S r u v-0|≤_ at hE
      rw [sub_zero] at hE
      change |interpolant S r u v|≤_
      apply hE.trans
      have hF : 0≤48*(κ*a)*C^2 := by positivity
      have hfv : 0≤48*(κ*a)*C^2*a := mul_nonneg hF geom.scale_nonnegative
      calc
        _ ≤ (48*(κ*a)*C^2)*a*M*N :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs hF)
            (geom.normal_bound i) (norm_nonneg _) hfv) (geom.conormal_bound i)
            (norm_nonneg _) (mul_nonneg hfv geom.normals_nonnegative)
        _ = B := by unfold B; ring
    have hF := hm (X i).A.future (geom.cell_scale i).1 (geom.inverse_shape i).1
      (geom.anchor_in_ball i).1 (geom.ball_in_patch i).1
    have hP := hm (X i).A.past (geom.cell_scale i).2 (geom.inverse_shape i).2
      (geom.anchor_in_ball i).2 (geom.ball_in_patch i).2
    have hJ := (X i).transition_physical_jump r
    have hAbs := congrArg abs hJ
    simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),abs_neg,
      AdjacentSpacelikeFacet.jumpForm,LinearMap.sub_apply] at hAbs
    change 2*|(X i).transition r|=|interpBilinear (X i).A.future r u v-interpBilinear (X i).A.past r u v| at hAbs
    have hbnd := (abs_sub _ _).trans (add_le_add hF hP)
    change |(X i).transition r|≤B
    linarith
  calc
    _ ≤ ∑ i : I, |(X i).transition r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I,(48*κ*C^2*M*N)*a^2 := Finset.sum_le_sum (fun i _=>htest i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

#print axioms actual_indexed_partial_star_linear_defect_scale_two
end
end SAQG.Sections.Gravity.ReggeInterpolation
