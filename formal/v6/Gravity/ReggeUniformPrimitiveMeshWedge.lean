import Gravity.ReggeRegisteredLiteralMeshMargins
import Gravity.ReggePhysicalFlatWedgeMargins
import Gravity.ReggePhysicalWedgeFrameBounds
import Gravity.ReggeAdaptiveHingeGeometry
import Gravity.ReggePhysicalCircuitUniformTaylor
import Gravity.ReggeAdaptiveVariation

/-! Derive the uniform primitive compact wedge class on the actual
admissible finite refinement, not on an auxiliary shape family. The
original face coercivity, common physical edge comparison and original
normal-area marking are the hypotheses used to get the chart constants. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1400000

theorem PhysicalDevelopedRegistry.indexedIncidence_facet_label {T H : Type}
    (D : PhysicalDevelopedRegistry T H) (h : H) (j : Fin (D.walk h).length) :
    let e := (D.walk h)[j.val]
    (D.indexedIncidence h j).A=D.A e.1 ∧ (D.indexedIncidence h j).i=e.2 := by
  intro e
  have he : D.hinge e=h := (D.covers h e).mp (List.getElem_mem j.isLt)
  let eq := congrArg (fun k => physicalAnchor D.A (D.ref k)) he
  have ht {P Q : PhysicalNormalPlane} (E : P=Q) (X : PlaneIncidence P) :
      ((E ▸ X : PlaneIncidence Q)).A=X.A ∧ ((E ▸ X : PlaneIncidence Q)).i=X.i := by
    cases E
    exact ⟨rfl,rfl⟩
  exact ht eq (D.incidence e)

theorem ProperParam.tangent_norm_le_dimensions {d : ℕ} (P : ProperParam d) (a : ℝ)
    (ha : 0≤a) (spokes : ∀ i,‖P.tangent (refAxis i)‖≤a) : ‖P.tangent‖≤(d:ℝ)*a := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  conv_lhs => rw [←refAxis_sum x,map_sum]
  calc
    _≤∑ i : Fin d,‖P.tangent (x i • refAxis i)‖ := norm_sum_le _ _
    _≤∑ _ : Fin d,‖x‖*a := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul]
      exact mul_le_mul (norm_le_pi_norm x i) (spokes i) (norm_nonneg _) (norm_nonneg _)
    _=_ := by simp [nsmul_eq_mul]; ring

theorem ProperParam.rebase_exact_gram_det {d : ℕ} (P : ProperParam d)
    (σ : Equiv.Perm (Option (Fin d))) : (P.rebaseParam σ).gram.det=P.gram.det := by
  have h : ((rebaseLinear σ).det)^2=1 := by
    simpa using ((sq_eq_sq_iff_abs_eq_abs (rebaseLinear σ).det (1:ℝ)).2
      (by rw [rebase_jacobian_one,abs_one]))
  rw [P.rebase_gram,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix']
  change (rebaseLinear σ).det*P.gram.det*(rebaseLinear σ).det=P.gram.det
  calc
    _ = P.gram.det*((rebaseLinear σ).det)^2 := by ring
    _ = _ := by rw [h,mul_one]

theorem PlaneIncidence.actual_lower_gram_det_is_anchor {P : PhysicalNormalPlane}
    (X : PlaneIncidence P) :
    ((X.A.lowerChart X.i).lowerGram (lowerLabel X.i)).det=P.triangle.gram.det := by
  let Q := X.A.facet.triangleProperParam X.i
  have E := P.triangle.same_vertices_rebased Q X.perm X.vertices
  have he : Q.gram.det=P.triangle.gram.det := by
    rw [←E,ProperParam.rebase_exact_gram_det]
  change (X.A.facet.triangleProperParam X.i).gram.det=P.triangle.gram.det at he
  rw [X.A.triangle_is_lower,SpacelikeAffineFacet.lower_proper_gram_eq] at he
  exact he

theorem UniformCausalShape.uniform_flat_primitive_wedges {Q T E H : ℕ→Type}
    {R : PhysicalFiniteRefinement Q T E H} (Ashape : UniformCausalShape R)
    (G : PhysicalGeodesicHistory R) (C : ℝ) (hC : 0<C)
    (shape : ∀ n q,‖((R.cell n q).S.frame.symm : Coord→L[ℝ] Coord)‖≤C) :
    ∃ Cg μ A : ℝ,0<μ ∧ 0≤A ∧
      (∀ n h i, let D := R.registry n
        actualCircuitWedgeGramMap (D.indexedIncidence h) (finRotate _) (D.localHingeScale h) i
          (flatNormalizedCircuitData (D.indexedIncidence h) (D.localHingeScale h))∈compactWedgeClass Cg μ) ∧
      (∀ n h i k l, let D := R.registry n; let X := D.indexedIncidence h
        let a := D.localHingeScale h; let P := physicalAnchor D.A (D.ref h)
        ‖a*(X i).after.directionCoeffs
          (normalizedWedgeFrame P a (X i).ray (X (finRotate _ i)).ray k) l‖≤A) := by
  let m := Ashape.margin/(81*C^2)
  let V := 1+6*‖flatPairContinuous‖^3
  let U := 1+2*‖flatPairContinuous‖^2
  let Hmin := 1/normalizedGramBudget 2 m
  let L := (Hmin/V)^2/(1000*(96*C^8)^2)
  let W := 2+9/m
  let A := C*C*W
  let Cg := ‖flatPairContinuous‖*W^2
  let μ := min Hmin (min (Hmin/U) (L/U))
  have hm : 0<m := by
    dsimp [m]
    exact div_pos Ashape.margin_pos (by positivity)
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
  have main (n : ℕ) (h : H n) (i : Fin ((R.registry n).walk h).length) :
      let D := R.registry n; let X := D.indexedIncidence h; let a := D.localHingeScale h
      let P := physicalAnchor D.A (D.ref h)
      let S := (X i).after; let u := (X i).ray; let v := (X (finRotate _ i)).ray
      P.flatNormalizedWedgeGram S a u v∈compactWedgeClass Cg μ ∧
      ∀ k l,‖a*S.directionCoeffs (normalizedWedgeFrame P a u v k) l‖≤A := by
    intro D X a P S u v
    let F (j : Fin (D.walk h).length) := (X j).A.lowerChart (X j).i
    let k (j : Fin (D.walk h).length) := lowerLabel (X j).i
    have all (j : Fin (D.walk h).length) : ActualNormalizedLowerFaceMargins (F j) (k j) a m := by
      dsimp only [F,k,X]
      have hl := D.indexedIncidence_facet_label h j
      rw [hl.1,hl.2]
      exact Ashape.actual_normalized_margins C hC shape n h j
    have hHold (j : Fin (D.walk h).length) : Hmin≤((F j).lowerGram (k j)).det/a^4 := by
      apply (div_le_iff₀ hBud).2
      simpa only [mul_comm] using (all j).hinge_lower
    have hVs (j : Fin (D.walk h).length) : (F j).gram.det/a^6≤V :=
      (all j).facet_upper.trans (by dsimp [V]; linarith)
    have hAnchor : ((F i).lowerGram (k i)).det=P.triangle.gram.det :=
      (X i).actual_lower_gram_det_is_anchor
    have hUpperH : P.triangle.gram.det/a^4≤U := by
      rw [←hAnchor]
      exact (all i).hinge_upper.trans (by dsimp [U]; linarith)
    have hz : Hmin≤P.triangle.gram.det/a^4 := by
      rw [←hAnchor]
      exact hHold i
    let j := finRotate _ i
    have hOr : SignedGramAngle.orientedArea u v≠0 := by
      have hpos := G.orientation_registered n h i
      change (if G.pos n h i then 0<SignedGramAngle.orientedArea u v else SignedGramAngle.orientedArea u v<0) at hpos
      cases he : G.pos n h i
      · exact (show SignedGramAngle.orientedArea u v<0 from by simpa [he] using hpos).ne
      · exact (show 0<SignedGramAngle.orientedArea u v from by simpa [he] using hpos).ne'
    have ha : 0<a := D.localHingeScale_pos h
    have hAs : 0<S.h := (X i).after_size
    have hS : a≤C*S.h := D.indexedAfter_hinge_scale_ratio (R.face n) C hC.le (shape n) h i
    have hCs : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C := by
      change ‖((D.indexedIncidence h i).after.frame.symm : Coord→L[ℝ] Coord)‖≤C
      rw [←(R.face n).indexedActualAfterCell_matches D h i]
      exact shape _ _
    have hDets := actual_flat_wedge_primitive_determinants (X i) (X j) (D.indexedIncidence_matches h i)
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
    have hinge : ‖P.triangle.tangent‖≤2*a := D.triangle_tangent_le_localHingeScale h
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
  refine ⟨Cg,μ,A,hμ,by dsimp [A]; positivity,?_ ,?_⟩
  · intro n h i
    exact (main n h i).1
  · intro n h i k l
    exact (main n h i).2 k l

#print axioms PhysicalDevelopedRegistry.indexedIncidence_facet_label
#print axioms ProperParam.tangent_norm_le_dimensions
#print axioms ProperParam.rebase_exact_gram_det
#print axioms PlaneIncidence.actual_lower_gram_det_is_anchor
#print axioms UniformCausalShape.uniform_flat_primitive_wedges
end
end SAQG.Sections.Gravity.ReggeInterpolation
