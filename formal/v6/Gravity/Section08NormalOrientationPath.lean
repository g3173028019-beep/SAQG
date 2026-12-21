import Gravity.GeometricFacetNormal
import Gravity.ProperCellFaceOrientation
import Gravity.ReggeHingeQuadrature
import Mathlib.Topology.Order.IntermediateValue

/-! Actual spacelike-face orientation along a finite rechart path. The future
normal is exactly the normalized projected time residual, not a freely
selected continuous field. A genuine omitted vertex cannot cross the
registered spacelike facet as long as the positive proper determinants and
same-face permutations persist along the path. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem actual_flat_pair_continuousOn {P : Type} [TopologicalSpace P] {s : Set P}
    {a b : P→Coord} (ca : ContinuousOn a s) (cb : ContinuousOn b s) :
    ContinuousOn (fun t=>flatPair (a t) (b t)) s :=
  (continuous_const.continuousOn.clm_apply (F:=Coord→L[ℝ]ℝ) (f:=fun _=>flatPairContinuous)
    ca).clm_apply cb

private theorem actual_path_det_continuousOn {P I : Type} [TopologicalSpace P]
    [Fintype I] [DecidableEq I] (A : P→Matrix I I ℝ) {s : Set P}
    (h : ∀ i j,ContinuousOn (fun t=>A t i j) s) :
    ContinuousOn (fun t=>(A t).det) s := by
  classical
  have p (σ : Equiv.Perm I) (J : Finset I) : ContinuousOn (fun t=>∏ i∈J,A t (σ i) i) s := by
    induction J using Finset.induction_on with
    | empty => simpa using (continuous_const.continuousOn : ContinuousOn (fun _ : P=>(1:ℝ)) s)
    | insert i J hi IH =>
      simp only [Finset.prod_insert hi]
      exact (h (σ i) i).mul IH
  have sum (J : Finset (Equiv.Perm I)) :
      ContinuousOn (fun t=>∑ σ∈J,(Equiv.Perm.sign σ : ℝ) * (∏ i,A t (σ i) i)) s := by
    induction J using Finset.induction_on with
    | empty => simpa using (continuous_const.continuousOn : ContinuousOn (fun _ : P=>(0:ℝ)) s)
    | insert σ J hσ IH =>
      simp only [Finset.sum_insert hσ]
      exact (continuous_const.continuousOn.mul (p σ Finset.univ)).add IH
  simpa only [Matrix.det_apply',zsmul_eq_mul] using sum Finset.univ

private theorem actual_path_cramer_continuousOn {P I : Type} [TopologicalSpace P]
    [Fintype I] [DecidableEq I] (A : P→Matrix I I ℝ) (b : P→(I→ℝ)) {s : Set P}
    (ca : ∀ i j,ContinuousOn (fun t=>A t i j) s)
    (cb : ∀ i,ContinuousOn (fun t=>b t i) s) :
    ContinuousOn (fun t=>(A t).cramer (b t)) s := by
  apply continuousOn_pi.2
  intro j
  simp only [Matrix.cramer_apply]
  apply actual_path_det_continuousOn
  intro i k
  by_cases hk : k=j
  · subst k
    simpa using cb i
  · have eq (t : P) : ((A t).updateCol j (b t)) i k=A t i k := by
      simp [hk]
    simpa only [eq] using ca i k

private theorem actual_facet_gram_path {P : Type} [TopologicalSpace P]
    (F : P→SpacelikeAffineFacet) {s : Set P}
    (ht : ∀ u,ContinuousOn (fun t=>(F t).tangent u) s) (i j : Fin 3) :
    ContinuousOn (fun t=>(F t).gram i j) s :=
  actual_flat_pair_continuousOn (ht _) (ht _)

theorem actual_computed_spacelike_normal_continuousOn {P : Type} [TopologicalSpace P]
    (F : P→SpacelikeAffineFacet) {s : Set P}
    (ht : ContinuousOn (fun t=>(F t).tangent) s) :
    ContinuousOn (fun t=>(F t).computedNormal) s := by
  have hT (u : Ref 3) := ht.clm_apply (continuous_const (y:=u)).continuousOn
  have hG := actual_facet_gram_path F hT
  have hDet := actual_path_det_continuousOn (fun t=>(F t).gram) hG
  have hB (i : Fin 3) : ContinuousOn (fun t=>(F t).timeCovector i) s :=
    actual_flat_pair_continuousOn continuous_const.continuousOn (hT _)
  have hC := actual_path_cramer_continuousOn (fun t=>(F t).gram)
    (fun t=>(F t).timeCovector) hG hB
  have hP : ContinuousOn (fun t=>(F t).timeProjection) s :=
    (hDet.inv₀ (fun t _=>(F t).gramDetPos.ne')).smul hC
  have hR : ContinuousOn (fun t=>(F t).timeResidual) s :=
    continuous_const.continuousOn.sub (ht.clm_apply hP)
  have hN : ContinuousOn
      (fun t=>Real.sqrt (-flatPair (F t).timeResidual (F t).timeResidual)) s :=
    Real.continuous_sqrt.comp_continuousOn ((actual_flat_pair_continuousOn hR hR).neg)
  exact (hN.inv₀ (fun t _=>(Real.sqrt_pos.mpr (neg_pos.mpr (F t).residual_is_timelike)).ne')).smul hR

theorem actual_strict_real_path_sign (f : ℝ→ℝ) {l r : ℝ}
    (cf : ContinuousOn f (Icc l r)) (nz : ∀ t∈Icc l r,f t≠0)
    {t : ℝ} (ht : t∈Icc l r) :
    (0<f t ↔ 0<f l) ∧ (f t<0 ↔ f l<0) := by
  have hsub : Icc l t ⊆ Icc l r := Icc_subset_Icc_right ht.2
  have pos : 0<f l → 0<f t := by
    intro h
    by_contra! no
    obtain ⟨x,hx,h0⟩ := intermediate_value_Icc' ht.1 (cf.mono hsub)
      (show (0:ℝ)∈Icc (f t) (f l) from ⟨no,h.le⟩)
    exact nz x (hsub hx) h0
  have neg : f l<0 → f t<0 := by
    intro h
    by_contra! no
    obtain ⟨x,hx,h0⟩ := intermediate_value_Icc ht.1 (cf.mono hsub)
      (show (0:ℝ)∈Icc (f l) (f t) from ⟨h.le,no⟩)
    exact nz x (hsub hx) h0
  have n0 := nz l (left_mem_Icc.mpr (ht.1.trans ht.2))
  constructor
  · refine ⟨fun h=>?_,pos⟩
    exact (lt_or_gt_of_ne n0).resolve_left (fun e=>(not_lt_of_ge h.le) (neg e))
  · refine ⟨fun h=>?_,neg⟩
    exact (lt_or_gt_of_ne n0).resolve_right (fun e=>(not_lt_of_ge h.le) (pos e))

theorem actual_computed_facet_apex_pair_nonzero
    (F : SpacelikeAffineFacet) (C : SpacelikeCell4)
    (j : Vtx) (σ : Equiv.Perm FacetLabel)
    (matchFace : ∀ i,(C.S.boundaryProperParam j).vertex i=F.toProperParam.vertex (σ i)) :
    flatPair F.computedNormal (C.S.boundaryApexVector j)≠0 := by
  have op := properFace_tangent_perp_match F.toProperParam (C.S.boundaryProperParam j)
    σ matchFace (C.S.boundaryOutward j) (C.S.boundary_normal_perp j)
  have sign := normal_is_signed F F.computedNormal (C.S.boundaryOutward j)
    F.computedNormal_unit (C.S.boundary_normal_unit C.size_pos C.lower_pos C.cap_pos j)
    F.computedNormal_perp op
  have ap := C.S.boundary_apex_pair C.size_pos C.lower_pos C.cap_pos j
  intro eq
  rcases sign with h|h
  · rw [h,eq] at ap
    exact (lt_irrefl 0) ap
  · rw [h,map_neg,LinearMap.neg_apply,eq,neg_zero] at ap
    exact (lt_irrefl 0) ap

theorem actual_computed_facet_apex_sign_persists
    (F : ℝ→SpacelikeAffineFacet) (C : ℝ→SpacelikeCell4) (j : Vtx) (σ : Equiv.Perm FacetLabel)
    (tangent : ContinuousOn (fun t=>(F t).tangent) (Icc (0:ℝ) 1))
    (vertices : ∀ i,ContinuousOn (fun t=>(C t).S.vertex i) (Icc (0:ℝ) 1))
    (matched : ∀ t∈Icc (0:ℝ) 1,∀ i,((C t).S.boundaryProperParam j).vertex i=
      (F t).toProperParam.vertex (σ i))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    let a := fun u=>flatPair (F u).computedNormal ((C u).S.boundaryApexVector j)
    (0<a t ↔ 0<a 0) ∧ (a t<0 ↔ a 0<0) := by
  have a : ContinuousOn (fun u=>(C u).S.boundaryApexVector j) (Icc (0:ℝ) 1) := by
    cases j with
    | none =>
      simpa only [AffineCell.cap_apex_is_vertex_difference,Pi.sub_def] using
        (vertices none).sub (vertices (some 0))
    | some k =>
      simpa only [AffineCell.lower_apex_is_vertex_difference,Pi.sub_def] using
        (vertices (some k)).sub (vertices none)
  exact actual_strict_real_path_sign _
    (actual_flat_pair_continuousOn (actual_computed_spacelike_normal_continuousOn F tangent) a)
    (fun u hu=>actual_computed_facet_apex_pair_nonzero (F u) (C u) j σ (matched u hu)) ht

#print axioms actual_flat_pair_continuousOn
#print axioms actual_computed_spacelike_normal_continuousOn
#print axioms actual_strict_real_path_sign
#print axioms actual_computed_facet_apex_pair_nonzero
#print axioms actual_computed_facet_apex_sign_persists
end
end SAQG.Sections.Gravity.ReggeInterpolation
