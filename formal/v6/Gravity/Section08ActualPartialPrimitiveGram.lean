import Gravity.ReggeUniformPrimitiveMeshWedge
import Gravity.Section08ActualNormalMeshPopulation
import Gravity.ReggeRegisteredGeodesicArea

/-! Uniform primitive strict Gram and bounded coefficients for an actual
partial closed star. The quantitative proof is based on its two true
facets in each common cell, not on existence of a whole target registry. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3600000

theorem actual_partial_closed_star_uniform_primitive_Gram (C m : ℝ) (hC : 0<C) (hm : 0<m) :
    ∃ Cg μ B : ℝ,0<μ ∧ 0≤B ∧ ∀ {I : Type} [Fintype I] {P : PhysicalNormalPlane}
      (X : I→PlaneIncidence P) (next : Equiv.Perm I) (a : ℝ),0<a→
      (∀ i, (X i).after=(X (next i)).before)→
      (∀ i,SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≠0)→
      (∀ i,‖((X i).after.frame.symm : Coord→L[ℝ] Coord)‖≤C)→
      (∀ i,a≤C*(X i).after.h)→(∀ i,(X i).after.h≤a)→
      (∀ i,ActualNormalizedLowerFaceMargins ((X i).A.lowerChart (X i).i) (lowerLabel (X i).i) a m)→
      (∀ i,actualCircuitWedgeGramMap X next a i (flatNormalizedCircuitData X a)∈compactWedgeClass Cg μ) ∧
      (∀ i k l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray (X (next i)).ray k) l‖≤B) := by
  let V := 1+6*‖flatPairContinuous‖^3
  let U := 1+2*‖flatPairContinuous‖^2
  let Hmin := 1/normalizedGramBudget 2 m
  let L := (Hmin/V)^2/(1000*(96*C^8)^2)
  let W := 2+9/m
  let A := C*C*W
  let Cg := ‖flatPairContinuous‖*W^2
  let μ := min Hmin (min (Hmin/U) (L/U))
  have hBud : 0<normalizedGramBudget 2 m := by unfold normalizedGramBudget; positivity
  have hH : 0<Hmin := by dsimp [Hmin]; positivity
  have hV : 0<V := by dsimp [V]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  have hL : 0<L := by dsimp [L]; positivity
  have hW : 2≤W := by
    dsimp only [W]
    exact le_add_of_nonneg_right (by positivity)
  have hW0 : 0≤W := (by norm_num : (0:ℝ)≤2).trans hW
  have hμ : 0<μ := lt_min hH (lt_min (div_pos hH hU) (div_pos hL hU))
  have hμ₀ : μ≤Hmin := min_le_left _ _
  have hμ₁ : μ*U≤Hmin := by
    apply (le_div_iff₀ hU).mp
    exact (min_le_right Hmin _).trans (min_le_left _ _)
  have hμ₂ : μ*U≤L := by
    apply (le_div_iff₀ hU).mp
    exact (min_le_right Hmin _).trans (min_le_right _ _)
  refine ⟨Cg,μ,A,hμ,by dsimp [A]; positivity,?_⟩
  intro I inst P X next a ha same orient shape ratio lowerScale all
  let F := fun j : I=>(X j).A.lowerChart (X j).i
  let k := fun j : I=>lowerLabel (X j).i
  have main (i : I) :
      P.flatNormalizedWedgeGram (X i).after a (X i).ray (X (next i)).ray∈compactWedgeClass Cg μ ∧
      ∀ j l,‖a*(X i).after.directionCoeffs (normalizedWedgeFrame P a (X i).ray (X (next i)).ray j) l‖≤A := by
    let S := (X i).after
    let u := (X i).ray
    let v := (X (next i)).ray
    have hHold (j : I) : Hmin≤((F j).lowerGram (k j)).det/a^4 := by
      apply (div_le_iff₀ hBud).2
      simpa only [mul_comm] using (all j).hinge_lower
    have hVs (j : I) : (F j).gram.det/a^6≤V :=
      (all j).facet_upper.trans (by dsimp [V]; linarith)
    have hAnchor : ((F i).lowerGram (k i)).det=P.triangle.gram.det :=
      (X i).actual_lower_gram_det_is_anchor
    have hUpperH : P.triangle.gram.det/a^4≤U := by
      rw [←hAnchor]
      exact (all i).hinge_upper.trans (by dsimp [U]; linarith)
    have hz : Hmin≤P.triangle.gram.det/a^4 := by
      rw [←hAnchor]
      exact hHold i
    let j := next i
    have hOr : SignedGramAngle.orientedArea u v≠0 := orient i
    have hAs : 0<S.h := (X i).after_size
    have hS : a≤C*S.h := ratio i
    have hCs : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C := shape i
    have hDets := actual_flat_wedge_primitive_determinants (X i) (X j) (same i)
      a C Hmin V ha hC hH hV hCs hS hOr hz
      (fun Z hZ => by rcases hZ with rfl|rfl; exact hHold i; exact hHold j)
      (fun Z hZ => by rcases hZ with rfl|rfl; exact hVs i; exact hVs j)
    let mG := P.flatNormalizedWedgeGram S a u v
    have hupp : ∀ j,‖P.physical (X j).ray‖≤W := by
      intro j
      have hn := (X j).physical_ray_norm_sq_of_lower_facet_margin a m 3 hm
        ((F j).toProperParam.tangent_norm_le_dimensions a ha.le (all j).normalized_spokes) (all j).normalized_coercive
      have hsq : (9:ℝ)/m≤W^2 := by
        dsimp [W]
        nlinarith [sq_nonneg ((9:ℝ)/m),show 0≤(9:ℝ)/m by positivity]
      have hn' : ‖P.physical (X j).ray‖^2≤(9:ℝ)/m := by
        simpa only [show (3:ℝ)^2=9 by norm_num] using hn
      exact (sq_le_sq₀ (norm_nonneg _) hW0).1 (hn'.trans hsq)
    have hinge : ‖P.triangle.tangent‖≤2*a := by
      apply P.triangle.tangent_norm_le_dimensions a ha.le
      intro q
      rw [←P.triangle.vertex_spoke,←(X i).afterHingeVertex_physical,←(X i).afterHingeVertex_physical]
      exact ((X i).after.side_length_le _ _).trans (by
        exact lowerScale i)
    let w := normalizedWedgeFrame P a u v
    have htilt (k : Fin 2) : ‖a⁻¹ • P.triangle.tangent (refAxis k)‖≤2 := by
      have hAxis : ‖refAxis k‖≤1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
        intro l
        by_cases he : k=l <;> simp [refAxis,he]
      have hh := ((P.triangle.tangent).le_opNorm (refAxis k)).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hAxis).trans hinge)
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ha.le)).trans_eq (by field_simp [ha.ne'])
    have hw (k : Fin 4) : ‖w k‖≤W := by
      fin_cases k
      · exact (htilt 0).trans hW
      · exact (htilt 1).trans hW
      · exact hupp i
      · exact hupp j
    have hN : ‖mG‖≤Cg := by
      apply (pi_norm_le_iff_of_nonneg (by dsimp [Cg]; positivity)).2
      intro k
      apply (pi_norm_le_iff_of_nonneg (by dsimp [Cg]; positivity)).2
      intro l
      dsimp only [mG]
      rw [P.flatNormalizedWedgeGram_apply S a ha.ne' hAs u v,Real.norm_eq_abs]
      have hh := flatPair_bound (w k) (w l)
      exact hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (hw k) (norm_nonneg flatPairContinuous))
        (hw l) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [Cg]; ring))
    have hSym (k l : Fin 4) : mG k l=mG l k := by
      dsimp only [mG]
      rw [P.flatNormalizedWedgeGram_apply S a ha.ne' hAs u v,
        P.flatNormalizedWedgeGram_apply S a ha.ne' hAs u v,flatPair_comm]
    have hTU : wedgeTangentDet mG≤U := by
      dsimp only [mG]
      rw [P.flatNormalizedWedgeGram_tangent_det S a ha.ne' hAs u v]
      exact hUpperH
    refine ⟨compactWedgeClass_of_geometric_Gram_determinants mG Cg μ U hμ hSym hN
      (hμ₀.trans hDets.1) hTU (hμ₁.trans hDets.2.1) (hμ₁.trans hDets.2.2.1) (hμ₂.trans hDets.2.2.2),?_⟩
    have hRatio : a/S.h≤C := (div_le_iff₀ hAs).2 hS
    simpa only [A,max_eq_right hW] using
      normalizedWedgeFrame_coeff_of_physical_bounds P S a C C W u v ha hAs hC.le hC.le hRatio hCs hinge (hupp i) (hupp j)
  refine ⟨?_,fun i=>(main i).2⟩
  intro i
  exact (main i).1

#print axioms actual_partial_closed_star_uniform_primitive_Gram
end
end SAQG.Sections.Gravity.ReggeInterpolation
