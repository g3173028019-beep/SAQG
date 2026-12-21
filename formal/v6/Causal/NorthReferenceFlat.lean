import Causal.NorthPoleContribution

/-! The reference north hinge is *actually flat*, rather than flat by a
hypothesis in the pole-row formula. Its three equatorial rays can be put in
one common normal plane because the common developed equatorial sum vanishes
after projection away from the tent pole. -/
namespace SAQG.Causal.FacetTransport
open FixedFacet
noncomputable section

theorem reference_native_branch : NativeBranchAt (0 : NorthLengthVariation) := by
  obtain ⟨U,_,h₀,H⟩ := reference_ring_measured_branch_common_open
  exact H 0 h₀

def globalNorthRay (i : Fin 3) : ℝ×ℝ :=
  let r := nativeProjection (ringCellPoint 0 0 4)
  let s := nativeProjection (ringCellPoint 0 0 3)
  if i=0 then (-r.1-s.1,-r.2-s.2) else if i=1 then r else s

theorem registered_reference_equator_rows_sum_to_zero (j : Fin 3) :
    northProjection 0 (.shell .E₁) (.shell (northEquator j))+
    northProjection 0 (.shell .E₂) (.shell (northEquator j))+
    northProjection 0 (.shell .E₃) (.shell (northEquator j))=0 := by
  fin_cases j <;> norm_num [northProjection,coneProjection,hingeGramDet,northHingeGram,apexGram,
    zero_variation_is_registered_reference,referenceSquared,referenceMetric,referenceAlpha,
    obliqueReferencePoint,obliqueEuclidean,referenceTiltForm,northEquator]

theorem registered_reference_projection_symmetric (i j : Fin 3) :
    northProjection 0 (.shell (northEquator i)) (.shell (northEquator j))=
    northProjection 0 (.shell (northEquator j)) (.shell (northEquator i)) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [northProjection,coneProjection,hingeGramDet,northHingeGram,apexGram,
      zero_variation_is_registered_reference,referenceSquared,referenceMetric,referenceAlpha,
      obliqueReferencePoint,obliqueEuclidean,referenceTiltForm,northEquator]

theorem global_reference_rays_realize_every_north_wedge (i j : Fin 3) :
    northProjection 0 (.shell (northEquator i)) (.shell (northEquator j))=
      lorentzDot (globalNorthRay i) (globalNorthRay j) := by
  let G (i j : Fin 3) := northProjection 0 (.shell (northEquator i)) (.shell (northEquator j))
  let F (i j : Fin 3) := lorentzDot (globalNorthRay i) (globalNorthRay j)
  have a : G 1 1=F 1 1 := projected_north_gram_actual 0 reference_native_branch 0 4 4
  have b : G 1 2=F 1 2 := projected_north_gram_actual 0 reference_native_branch 0 4 3
  have c : G 2 1=F 2 1 := projected_north_gram_actual 0 reference_native_branch 0 3 4
  have d : G 2 2=F 2 2 := projected_north_gram_actual 0 reference_native_branch 0 3 3
  have gr (k : Fin 3) : G 0 k+G 1 k+G 2 k=0 := registered_reference_equator_rows_sum_to_zero k
  have fr (k : Fin 3) : F 0 k+F 1 k+F 2 k=0 := by
    dsimp only [F]
    have p₀ : globalNorthRay 0 =
        (-(globalNorthRay 1).1-(globalNorthRay 2).1,-(globalNorthRay 1).2-(globalNorthRay 2).2) := rfl
    nth_rw 1 [p₀]
    unfold lorentzDot
    ring
  have gs (i j : Fin 3) : G i j=G j i := registered_reference_projection_symmetric i j
  have fs (i j : Fin 3) : F i j=F j i := by dsimp only [F,lorentzDot]; ring
  have f01 : G 0 1=F 0 1 := by linarith [gr 1,fr 1]
  have f02 : G 0 2=F 0 2 := by linarith [gr 2,fr 2]
  have f10 : G 1 0=F 1 0 := by rw [gs 1 0,fs 1 0,f01]
  have f20 : G 2 0=F 2 0 := by rw [gs 2 0,fs 2 0,f02]
  have f00 : G 0 0=F 0 0 := by linarith [gr 0,fr 0]
  change G i j=F i j
  fin_cases i <;> fin_cases j <;> assumption

theorem reference_equator_ray_order (k : Fin 3) :
    0<orientedDet (globalNorthRay (k+1)) (globalNorthRay (k+2)) := by
  have hp : 0<orientedDet (globalNorthRay 1) (globalNorthRay 2) := by
    change 0<orientedDet (nativeProjection (ringCellPoint 0 0 4))
      (nativeProjection (ringCellPoint 0 0 3))
    rw [ring_cell_point_four,ring_cell_point_three]
    simpa [orientedDet,northPlaneDet,nativeProjection,fromTuple] using
      native_order_is_positive 0 reference_native_branch 0
  have p₀ : globalNorthRay 0 =
      (-(globalNorthRay 1).1-(globalNorthRay 2).1,-(globalNorthRay 1).2-(globalNorthRay 2).2) := rfl
  have e₀ : orientedDet (globalNorthRay 2) (globalNorthRay 0)=
      orientedDet (globalNorthRay 1) (globalNorthRay 2) := by
    rw [p₀]
    unfold orientedDet
    ring
  have e₁ : orientedDet (globalNorthRay 0) (globalNorthRay 1)=
      orientedDet (globalNorthRay 1) (globalNorthRay 2) := by
    rw [p₀]
    unfold orientedDet
    ring
  fin_cases k
  · exact hp
  · change 0<orientedDet (globalNorthRay 2) (globalNorthRay 0)
    rw [e₀]
    exact hp
  · change 0<orientedDet (globalNorthRay 0) (globalNorthRay 1)
    rw [e₁]
    exact hp

theorem reference_equator_rays_spacelike (k : Fin 3) :
    0<(globalNorthRay k).2^2-(globalNorthRay k).1^2 := by
  have E (l : Fin 3) := (north_gram_strict 0 reference_native_branch l).1
  have p (l : Fin 3) : northU 0 l =
      lorentzDot (globalNorthRay (l+1)) (globalNorthRay (l+1)) :=
    global_reference_rays_realize_every_north_wedge (l+1) (l+1)
  have hp (l : Fin 3) : 0<(globalNorthRay (l+1)).2^2-(globalNorthRay (l+1)).1^2 := by
    have e := E l
    rw [p] at e
    simpa [lorentzDot,pow_two,sub_eq_add_neg,add_comm] using e
  fin_cases k
  · exact hp 2
  · exact hp 0
  · exact hp 1

def referenceEquatorRapidity (k : Fin 3) : ℝ :=
  measuredBeta (globalNorthRay k).1 (globalNorthRay k).2

private theorem referenceRay_rep (i : Fin 3) :
    spacelikeRay (rayRadius (globalNorthRay i).1 (globalNorthRay i).2)
      (axialSign (globalNorthRay i).2) (referenceEquatorRapidity i)=globalNorthRay i := by
  have h := (measuredSpacelikeRay_exact _ _ (reference_equator_rays_spacelike i)).symm
  unfold referenceEquatorRapidity spacelikeRay
  have he : (rayRadius (globalNorthRay i).1 (globalNorthRay i).2)*
      axialSign (globalNorthRay i).2=axialSign (globalNorthRay i).2*
      rayRadius (globalNorthRay i).1 (globalNorthRay i).2 := mul_comm _ _
  simp only [he]
  exact h

theorem reference_turn_is_difference_in_one_frame (k : Fin 3) :
    northLengthTurn 0 k =
      referenceEquatorRapidity (k+2)-referenceEquatorRapidity (k+1) := by
  let i := k+1
  let j := k+2
  let r (i : Fin 3) := rayRadius (globalNorthRay i).1 (globalNorthRay i).2
  let s (i : Fin 3) := axialSign (globalNorthRay i).2
  have hg (l m : Fin 3) := global_reference_rays_realize_every_north_wedge l m
  have e : northLengthTurn 0 k =
      canonicalGramTurn (lorentzDot (globalNorthRay i) (globalNorthRay i))
        (lorentzDot (globalNorthRay j) (globalNorthRay j))
        (lorentzDot (globalNorthRay i) (globalNorthRay j)) := by
    change canonicalGramTurn
      (northProjection 0 (.shell (northEquator i)) (.shell (northEquator i)))
      (northProjection 0 (.shell (northEquator j)) (.shell (northEquator j)))
      (northProjection 0 (.shell (northEquator i)) (.shell (northEquator j))) = _
    rw [hg i i,hg j j,hg i j]
  rw [e,←referenceRay_rep i,←referenceRay_rep j]
  refine canonical_turn_from_positive_circuit _ _ (r i) (r j) (s i) (s j)
    (Real.sqrt_pos.2 (reference_equator_rays_spacelike i))
    (Real.sqrt_pos.2 (reference_equator_rays_spacelike j))
    (axial_sign_sq _) (axial_sign_sq _) ?_
  rw [referenceRay_rep,referenceRay_rep]
  exact reference_equator_ray_order k

theorem north_reference_defect_zero : northLengthDefect 0=0 := by
  unfold northLengthDefect
  rw [reference_turn_is_difference_in_one_frame,reference_turn_is_difference_in_one_frame,
    reference_turn_is_difference_in_one_frame]
  change (referenceEquatorRapidity 2-referenceEquatorRapidity 1)+
    (referenceEquatorRapidity 0-referenceEquatorRapidity 2)+
    (referenceEquatorRapidity 1-referenceEquatorRapidity 0)=0
  ring

/-- At this actual source reference (not an assumed flat branch), the
north summand of the pole Hessian is precisely (c A_{U,u} ∂_v ε_U). -/
theorem north_reference_pole_row (charge : ℝ) (v : NorthLengthVariation) :
    HasDerivAt (fun t => northPoleWork charge (northLine 0 v t))
      (charge*northPoleCoefficient 0*northDefectDirection 0 v) 0 := by
  obtain ⟨S,ho,h₀,hS⟩ := reference_ring_measured_branch_common_open
  have H := north_contribution_to_pole_row S ho hS charge 0 v h₀
  simpa only [north_reference_defect_zero,mul_zero,zero_add,mul_assoc] using H

/-- This is the identity on the actual native normal plane only at the
developed reference; no zero defect is imposed on perturbations. -/
theorem north_reference_native_holonomy_is_flat (p : ℝ×ℝ) :
    let R := actualNativeRing 0 reference_native_branch
    R.holonomy (R.localVertex 0 .old+chartNormal.put p)=
      R.localVertex 0 .old+chartNormal.put p := by
  have e := (actualMeasuredNativeRing 0 reference_native_branch).actual_holonomy_boost_is_minus_defect p
  have h : (actualMeasuredNativeRing 0 reference_native_branch).defect=0 :=
    (north_length_defect_is_native 0 reference_native_branch).symm.trans north_reference_defect_zero
  rw [h,neg_zero,exact_boost_zero] at e
  exact e

#print axioms north_reference_defect_zero
#print axioms north_reference_pole_row
#print axioms north_reference_native_holonomy_is_flat
end
end SAQG.Causal.FacetTransport
