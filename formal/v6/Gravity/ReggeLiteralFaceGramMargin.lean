import Gravity.ReggeCoerciveDeterminant
import Gravity.ReggePhysicalWeakLimit
import Gravity.ReggeHingeQuadrature

/-! Quantitative normalized face Gram margins from actual geometric
coercivity, preserved under the facet vertex rebasing of the registered
mesh. The source condition is applied to the actual cell boundary chart
before following its explicit permutation to the registered face. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 800000

theorem rebaseLinear_norm_le_dimension {n : ℕ} (σ : Equiv.Perm (Option (Fin n)))
    (x : Ref n) : ‖rebaseLinear σ x‖≤(n:ℝ)*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖linearWeight (σ (some i)) x‖≤_
  cases σ (some i) with
  | none =>
    change ‖(-(∑ j : Fin n, ContinuousLinearMap.proj j : Ref n →L[ℝ] ℝ)) x‖≤_
    have he : (∑ j : Fin n, (ContinuousLinearMap.proj j : Ref n →L[ℝ] ℝ)) x =
        ∑ j : Fin n, x j := by
      change (∑ j : Fin n, (ContinuousLinearMap.proj j : Ref n →L[ℝ] ℝ)).toLinearMap x = _
      rw [ContinuousLinearMap.toLinearMap_sum,LinearMap.sum_apply]
      rfl
    change ‖-((∑ j : Fin n, (ContinuousLinearMap.proj j : Ref n →L[ℝ] ℝ)) x)‖≤_
    rw [he,norm_neg]
    calc
      _≤∑ j : Fin n,‖x j‖ := norm_sum_le _ _
      _≤∑ _ : Fin n,‖x‖ := Finset.sum_le_sum (fun j _ => norm_le_pi_norm x j)
      _=_ := by simp [nsmul_eq_mul]
  | some j =>
    change ‖x j‖≤_
    exact (norm_le_pi_norm x j).trans
      (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.zero_lt_of_lt j.isLt)))

theorem three_face_rebase_coercive (P : ProperParam 3)
    (σ : Equiv.Perm (Option (Fin 3))) (b : ℝ) (hb : 0≤b)
    (hc : ∀ u : Ref 3,b*‖u‖^2≤lorentz (P.tangent u) (P.tangent u)) (u : Ref 3) :
    (b/9)*‖u‖^2≤lorentz ((P.rebaseParam σ).tangent u) ((P.rebaseParam σ).tangent u) := by
  have hn : ‖u‖≤3*‖rebaseLinear σ u‖ := by
    simpa only [rebaseLinear_inverse σ u,Nat.cast_ofNat] using
      rebaseLinear_norm_le_dimension σ.symm (rebaseLinear σ u)
  calc
    _ ≤ (b/9)*(3*‖rebaseLinear σ u‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity)
    _ = b*‖rebaseLinear σ u‖^2 := by ring
    _ ≤ _ := hc _

theorem TrueInteriorFace.future_facet_literal_coercivity {U V : SpacelikeCell4}
    {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (I : TrueInteriorFace U V u v A) (b : ℝ) (hb : 0≤b)
    (hc : ∀ x : Ref 3,b*‖x‖^2≤lorentz (((U.S.boundaryProperParam u).tangent) x)
      (((U.S.boundaryProperParam u).tangent) x)) (x : Ref 3) :
    (b/9)*‖x‖^2≤lorentz (A.facet.tangent x) (A.facet.tangent x) := by
  let P := U.S.boundaryProperParam u
  let Q := A.facet.toProperParam
  have E := Q.same_vertices_rebased P I.future_perm I.future_vertices
  have hcopy := three_face_rebase_coercive P I.future_perm b hb hc x
  rw [E] at hcopy
  exact hcopy

theorem TrueInteriorFace.past_facet_literal_coercivity {U V : SpacelikeCell4}
    {u v : Vtx} {A : AdjacentSpacelikeFacet}
    (I : TrueInteriorFace U V u v A) (b : ℝ) (hb : 0≤b)
    (hc : ∀ x : Ref 3,b*‖x‖^2≤lorentz (((V.S.boundaryProperParam v).tangent) x)
      (((V.S.boundaryProperParam v).tangent) x)) (x : Ref 3) :
    (b/9)*‖x‖^2≤lorentz (A.facet.tangent x) (A.facet.tangent x) := by
  let P := V.S.boundaryProperParam v
  let Q := A.facet.toProperParam
  have E := Q.same_vertices_rebased P I.past_perm I.past_vertices
  have hcopy := three_face_rebase_coercive P I.past_perm b hb hc x
  rw [E] at hcopy
  exact hcopy

theorem AdjacentSpacelikeFacet.lower_chart_literal_coercivity
    (A : AdjacentSpacelikeFacet) (i : TriangleLabel) (b : ℝ) (hb : 0≤b)
    (hc : ∀ u : Ref 3,b*‖u‖^2≤lorentz (A.facet.tangent u) (A.facet.tangent u))
    (u : Ref 3) : (b/9)*‖u‖^2≤lorentz ((A.lowerChart i).tangent u) ((A.lowerChart i).tangent u) := by
  cases i with
  | none => exact three_face_rebase_coercive A.facet.toProperParam (capSwap 0) b hb hc u
  | some i =>
    exact (mul_le_mul_of_nonneg_right (div_le_self hb (by norm_num)) (sq_nonneg _)).trans (hc u)

theorem norm_facet_insert_zero (k : Fin 3) (u : Ref 2) :
    ‖k.insertNth (α := fun _ => ℝ) (0:ℝ) u‖=‖u‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    exact Fin.succAboveCases k
      (by simpa only [Fin.insertNth_apply_same,norm_zero] using (norm_nonneg u))
      (fun j => by simpa only [Fin.insertNth_apply_succAbove] using norm_le_pi_norm u j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro j
    simpa only [Fin.insertNth_apply_succAbove] using norm_le_pi_norm (k.insertNth (α := fun _ => ℝ) (0:ℝ) u) (k.succAbove j)

theorem ProperParam.gram_quadratic_lorentz {d : ℕ} (P : ProperParam d) (u : Ref d) :
    u ⬝ᵥ (P.gram *ᵥ u) = lorentz (P.tangent u) (P.tangent u) := by
  rw [←Matrix.toBilin'_apply',ProperParam.gram,Matrix.toBilin'_toMatrix']
  rfl

theorem ProperParam.normalized_gram_bounds_from_actual_spokes {d : ℕ}
    (P : ProperParam d) (a m : ℝ) (ha : 0<a) (hm : 0<m) (hd : 0<P.gram.det)
    (coercive : ∀ u : Ref d,m*a^2*‖u‖^2≤lorentz (P.tangent u) (P.tangent u))
    (allSpokes : ∀ i,‖P.tangent (refAxis i)‖≤a) :
    1 ≤ ((d.factorial:ℝ)*((d:ℝ)/m)^d)*(P.gram.det/a^(2*d)) ∧
      P.gram.det/a^(2*d)≤(d.factorial:ℝ)*‖flatPairContinuous‖^d := by
  let G : Matrix (Fin d) (Fin d) ℝ := (a^2)⁻¹ • P.gram
  have hscale : G.det=P.gram.det/a^(2*d) := by
    dsimp only [G]
    rw [Matrix.det_smul,Fintype.card_fin,inv_pow,←pow_mul]
    ring
  have hpos : 0<G.det := by rw [hscale]; exact div_pos hd (pow_pos ha _)
  have hc (u : Ref d) : m*‖u‖^2≤u ⬝ᵥ (G *ᵥ u) := by
    dsimp only [G]
    rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,P.gram_quadratic_lorentz u]
    calc
      _ = (a^2)⁻¹*(m*a^2*‖u‖^2) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (coercive u) (by positivity)
  have hC : ∀ i j,|G i j|≤‖flatPairContinuous‖ := by
    intro i j
    change |(a^2)⁻¹*(P.gram i j)|≤_
    rw [P.gram_apply,abs_mul,abs_of_nonneg (by positivity : 0≤(a^2)⁻¹)]
    have hB : |lorentz (P.tangent (refAxis i)) (P.tangent (refAxis j))|≤‖flatPairContinuous‖*a*a := by
      refine (flatPair_bound _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (allSpokes i) (norm_nonneg flatPairContinuous))
        (allSpokes j) (norm_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by field_simp [ha.ne'])
  rw [←hscale]
  exact ⟨coercive_positive_gram_det_lower G m hm hpos hc,
    (le_abs_self _).trans (abs_matrix_det_le_factorial_bound G ‖flatPairContinuous‖ hC)⟩

#print axioms TrueInteriorFace.future_facet_literal_coercivity
#print axioms TrueInteriorFace.past_facet_literal_coercivity
#print axioms AdjacentSpacelikeFacet.lower_chart_literal_coercivity
#print axioms ProperParam.normalized_gram_bounds_from_actual_spokes
end
end SAQG.Sections.Gravity.ReggeInterpolation
