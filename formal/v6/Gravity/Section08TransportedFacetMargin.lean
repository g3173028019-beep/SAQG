import Mathlib.LinearAlgebra.Matrix.PosDef
import Gravity.Section08RechartedMeshImage
import Gravity.ReggeUniformPrimitiveMeshWedge

/-! Transport the actual strict physical facet inequalities to the
normal chart's constant inertial background. The margin loss is
derived from the exact moved side tangents and operator drift; it
does not assert that arbitrary remote facets lie in the chart. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar SimplexStokes
open scoped Topology Matrix
noncomputable section
set_option maxHeartbeats 1800000

theorem AffineCell.original_transport_physicalLinear
    (S : AffineCell) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord)
    (B : ℝ) (hB : 0<B) (normJ : ‖(J : Coord→L[ℝ] Coord)‖≤B) :
    (S.transportCell Ψ J B hB normJ).physicalLinear=(J : Coord→L[ℝ] Coord).comp S.physicalLinear := by
  apply ContinuousLinearMap.ext
  intro x
  change (B*S.h) • rescalingEquiv B hB (J (S.frame x))=J (S.h • S.frame x)
  rw [rescalingEquiv_apply,smul_smul,map_smul,show B*S.h*B⁻¹=S.h by field_simp [hB.ne']]

theorem AffineCell.original_transport_boundary_tangent
    (S : AffineCell) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord)
    (B : ℝ) (hB : 0<B) (normJ : ‖(J : Coord→L[ℝ] Coord)‖≤B) (j : Vtx) (v : Ref 3) :
    ((S.transportCell Ψ J B hB normJ).boundaryProperParam j).tangent v=
      J ((S.boundaryProperParam j).tangent v) := by
  cases j with
  | none =>
    change ((S.transportCell Ψ J B hB normJ).rebaseCell (lowerCapSwap 3 0)).physicalLinear (insertZeroCLM 0 v)=
      J ((S.rebaseCell (lowerCapSwap 3 0)).physicalLinear (insertZeroCLM 0 v))
    rw [AffineCell.rebase_physicalLinear,AffineCell.rebase_physicalLinear,S.original_transport_physicalLinear]
    rfl
  | some j =>
    change (S.transportCell Ψ J B hB normJ).physicalLinear (insertZeroCLM j v)=
      J (S.physicalLinear (insertZeroCLM j v))
    rw [S.original_transport_physicalLinear]
    rfl

theorem AffineCell.original_actual_boundary_tangent_bound (S : AffineCell) (j : Vtx) (v : Ref 3) :
    ‖(S.boundaryProperParam j).tangent v‖≤3 * |S.h| * ‖v‖ := by
  let P := S.boundaryProperParam j
  have hv (i : Fin 3) : ‖P.tangent (refAxis i)‖≤|S.h| := by
    have W := le_abs_self S.h
    rw [←P.vertex_spoke]
    cases j with
    | none =>
      change ‖(S.capProperParam 0).vertex (some i)-(S.capProperParam 0).vertex none‖≤_
      rw [S.capProper_vertex,S.capProper_vertex]
      change ‖S.vertex (some (cellCapVertexIndex 0 (some i)))-S.vertex (some (cellCapVertexIndex 0 none))‖≤_
      exact (S.side_length_le _ _).trans W
    | some k =>
      change ‖(S.lowerProperParam k).vertex (some i)-(S.lowerProperParam k).vertex none‖≤_
      change ‖(S.base+S.physicalLinear (insertZeroCLM k (refAxis i)))-(S.base+S.physicalLinear (insertZeroCLM k 0))‖≤_
      rw [insertZeroCLM_axis,map_zero,map_zero,add_zero]
      have e : S.vertex none=S.base := by simp [AffineCell.vertex,refVertex]
      calc
        _ = ‖S.vertex (some (k.succAbove i))-S.vertex none‖ := by rw [e]; rfl
        _ ≤ S.h := S.side_length_le _ _
        _ ≤ _ := W
  have H := P.tangent_norm_le_dimensions (abs S.h) (abs_nonneg _) hv
  exact (P.tangent.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast H) (norm_nonneg _))

theorem actual_frozen_metric_facet_transport_quadratic_error
    (J N : Coord→L[ℝ] Coord) (B D ε : ℝ)
    (hJ : ‖J‖≤B) (hN : ‖N‖≤D) (drift : ‖J-N‖≤ε) (x : Coord) :
    |flatPair (J x) (J x)-flatPair (N x) (N x)|≤
      ‖flatPairContinuous‖*ε*(B+D)*‖x‖^2 := by
  have BJ : ‖J x‖≤B*‖x‖ := (J.le_opNorm x).trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have BN : ‖N x‖≤D*‖x‖ := (N.le_opNorm x).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  have E : ‖J x - N x‖≤ε*‖x‖ := ((J-N).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right drift (norm_nonneg _))
  have e : flatPair (J x) (J x)-flatPair (N x) (N x)=
      flatPair (J x-N x) (J x)+flatPair (N x) (J x-N x) := by
    simp only [map_sub,LinearMap.sub_apply]
    ring
  have h1 := mul_le_mul ((mul_le_mul_of_nonneg_left E (norm_nonneg flatPairContinuous))) BJ
    (norm_nonneg _) (by positivity [(norm_nonneg (J-N)).trans drift])
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left BN (norm_nonneg flatPairContinuous)) E
    (norm_nonneg _) (by positivity [(norm_nonneg N).trans hN])
  rw [e]
  exact ((abs_add_le _ _).trans (add_le_add ((flatPair_bound _ _).trans h1)
    ((flatPair_bound _ _).trans h2))).trans_eq (by ring)

theorem original_transported_facet_preserves_quantitative_strict_margin
    (S : AffineCell) (Ψ : Coord→Coord) (J : Coord≃L[ℝ] Coord) (N : Coord→L[ℝ] Coord)
    (B D ε L m μ : ℝ) (hB : 0<B) (hD : 0≤D) (he : 0≤ε) (_hL : 0≤L)
    (hJ : ‖(J : Coord→L[ℝ] Coord)‖≤B) (hN : ‖N‖≤D)
    (drift : ‖(J : Coord→L[ℝ] Coord)-N‖≤ε)
    (_strict : 0<μ) (remain : μ*B^2+‖flatPairContinuous‖*ε*(B+D)*L^2≤m)
    (g₀ : EdgeMetric Coord) (inertial : ∀ x,g₀ x x=flatPair (N x) (N x))
    (oldMargin : ∀ j v,m*S.h^2*‖v‖^2≤g₀ ((S.boundaryProperParam j).tangent v) ((S.boundaryProperParam j).tangent v))
    (tangent : ∀ j v,‖(S.boundaryProperParam j).tangent v‖≤L * |S.h| * ‖v‖) :
    ∀ j v,μ*(S.transportCell Ψ J B hB hJ).h^2*‖v‖^2≤
      lorentz (((S.transportCell Ψ J B hB hJ).boundaryProperParam j).tangent v)
        (((S.transportCell Ψ J B hB hJ).boundaryProperParam j).tangent v) := by
  intro j v
  let x := (S.boundaryProperParam j).tangent v
  rw [S.original_transport_boundary_tangent]
  change μ*(B*S.h)^2*‖v‖^2≤flatPair (J x) (J x)
  have ref := oldMargin j v
  change m*S.h^2*‖v‖^2≤g₀ x x at ref
  rw [inertial] at ref
  have E := (abs_le.mp (actual_frozen_metric_facet_transport_quadratic_error _ N B D ε hJ hN drift x)).1
  have h₀ : 0≤‖flatPairContinuous‖*ε*(B+D) := by positivity
  have X : ‖flatPairContinuous‖*ε*(B+D)*‖x‖^2≤
      (‖flatPairContinuous‖*ε*(B+D)*L^2)*(S.h^2*‖v‖^2) := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (tangent j v) 2) h₀).trans_eq
    rw [mul_pow,mul_pow,sq_abs]
    ring
  have R := mul_le_mul_of_nonneg_right remain (mul_nonneg (sq_nonneg S.h) (sq_nonneg ‖v‖))
  have Sg : μ*(B*S.h)^2*‖v‖^2=(μ*B^2)*(S.h^2*‖v‖^2) := by ring
  rw [Sg]
  change -(‖flatPairContinuous‖*ε*(B+D)*‖x‖^2)≤flatPair (J x) (J x)-flatPair (N x) (N x) at E
  ring_nf at R ref E X ⊢
  linarith only [E,X,R,ref]

theorem ProperParam.original_positive_det_from_facet_coercivity (P : ProperParam 3)
    (c : ℝ) (hc : 0<c) (margin : ∀ v,c*‖v‖^2≤lorentz (P.tangent v) (P.tangent v)) :
    0<P.gram.det := by
  have pos : P.gram.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · exact pos.det_pos
  · change P.gramᴴ=P.gram
    ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,ProperParam.gram_apply]
    exact flatPair_comm _ _
  · intro v hv
    rw [star_trivial,P.gram_quadratic_lorentz]
    exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) _)).trans_le (margin v)

def actual_spacelike_cell_of_transported_margin (S : AffineCell) (hS : 0<S.h)
    (μ : ℝ) (hμ : 0<μ)
    (margin : ∀ j v,μ*S.h^2*‖v‖^2≤lorentz ((S.boundaryProperParam j).tangent v)
      ((S.boundaryProperParam j).tangent v)) : SpacelikeCell4 where
  S := S
  size_pos := hS
  lower_pos j := by
    rw [←S.lowerProperParam_gram]
    exact (S.boundaryProperParam (some j)).original_positive_det_from_facet_coercivity _
      (mul_pos hμ (sq_pos_of_pos hS)) (margin (some j))
  cap_pos := by
    rw [←(S.rebaseCell (lowerCapSwap 3 0)).lowerProperParam_gram]
    exact (S.boundaryProperParam none).original_positive_det_from_facet_coercivity _
      (mul_pos hμ (sq_pos_of_pos hS)) (margin none)

#print axioms AffineCell.original_transport_boundary_tangent
#print axioms AffineCell.original_actual_boundary_tangent_bound
#print axioms actual_frozen_metric_facet_transport_quadratic_error
#print axioms original_transported_facet_preserves_quantitative_strict_margin
#print axioms actual_spacelike_cell_of_transported_margin
end
end SAQG.Sections.Gravity.ReggeInterpolation
