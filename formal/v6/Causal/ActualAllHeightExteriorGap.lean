import Causal.ActualAllHeightCellVolume
import Causal.ActualAllHeightExteriorTangent

/-! Exact Lorentz signature of each true exterior normal plane on
every positive-width span of the same compact registered family.
Positive self-norms of both chosen projected rays are a separate
condition; the Lorentzian determinant alone does not imply them. -/
namespace SAQG.Causal.FacetTransport
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 650000

private theorem local_hinge_projected_cross_symm (M : M4) (S : Mᵀ=M) :
    localHingeScalarProjection M 1 0=localHingeScalarProjection M 0 1 := by
  have m (i j : Fin 4) : M j i=M i j := congrArg (fun A : M4 => A i j) S
  have m20 : M 2 0=M 0 2 := m 0 2
  have m30 : M 3 0=M 0 3 := m 0 3
  have m21 : M 2 1=M 1 2 := m 1 2
  have m31 : M 3 1=M 1 3 := m 1 3
  have m32 : M 3 2=M 2 3 := m 2 3
  unfold localHingeScalarProjection
  change M 3 2-(M 1 1*M 3 0*M 0 2-M 0 1*(M 3 0*M 1 2+M 3 1*M 0 2)+M 0 0*M 3 1*M 1 2)/
    (M 0 0*M 1 1-M 0 1^2)=M 2 3-(M 1 1*M 2 0*M 0 3-M 0 1*(M 2 0*M 1 3+M 2 1*M 0 3)+M 0 0*M 2 1*M 1 3)/
    (M 0 0*M 1 1-M 0 1^2)
  rw [m20,m30,m21,m31,m32]
  ring

theorem local_open_hinge_gap_of_negative_cell_det (M : M4) (S : Mᵀ=M)
    (p : 0<(localTangentBlock M).det) (v : M.det<0) :
    0<(localHingeScalarProjection M 0 1)^2-
      localHingeScalarProjection M 0 0*localHingeScalarProjection M 1 1 := by
  let u := localHingeScalarProjection M 0 0
  let w := localHingeScalarProjection M 1 1
  let g := localHingeScalarProjection M 0 1
  have P (i j : Fin 2) := actual_local_schur_is_scalar_projection M S p.ne' i j
  have R : hingeNormalSchur (localTangentBlock M) (localUpperBlock M) (localLowerBlock M) (localRayBlock M)
      =!![u,g;g,w] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact P 0 0
    · exact P 0 1
    · exact (P 1 0).trans (local_hinge_projected_cross_symm M S)
    · exact P 1 1
  have D := actual_hinge_block_determinant (localTangentBlock M) (localUpperBlock M)
    (localLowerBlock M) (localRayBlock M) p.ne'
  have E : (!![u,g;g,w] : Matrix (Fin 2) (Fin 2) ℝ).det=u*w-g*g := by
    norm_num [Matrix.det_fin_two]
  rw [← local_split_gram_blocks,det_submatrix_equiv_self,R,E] at D
  change 0<g^2-u*w
  by_contra! z
  have pos : 0≤(localTangentBlock M).det*(u*w-g*g) := mul_nonneg p.le (by nlinarith)
  rw [← D] at pos
  exact (not_le_of_gt v) pos

theorem actual_height_exterior_normal_gap_positive {x y : ℝ} (W : x<y)
    (X : 1≤x) (Y : y≤3) (h : RegisteredOpenHinge) (s : Bool×Fin 3)
    (hs : s∈hingeCells h.hinge) :
    let d := heightRegistration x y
    0<(registeredExteriorGram d h h.ray0 (h.ray1 s))^2-
      registeredExteriorGram d h h.ray0 h.ray0*registeredExteriorGram d h (h.ray1 s) (h.ray1 s) := by
  let d := heightRegistration x y
  let M := registeredHingeGram d (.inr h) s
  have p : 0<(localTangentBlock M).det := by
    rw [local_tangent_det_scalar M (registered_local_hinge_gram_is_symmetric d (.inr h) s)]
    exact actual_all_height_exterior_tangent_positive X (W.le.trans Y) (X.trans W.le) Y h
  have hh : (.inr h : AllRegisteredHinge)∈registeredCellHinges s := Finset.mem_filter.2 ⟨Finset.mem_univ _,hs⟩
  have E := picked_hinge_permutation_reads s (.inr h) hh
  have V : M.det<0 := by
    change (registeredHingeGram d (.inr h) s).det<0
    rw [registered_local_frame_is_reread_of_cell d s _ _ E,affine_rebased_gram_determinant]
    exact actual_all_height_cell_det_negative W s
  have G := local_open_hinge_gap_of_negative_cell_det M (registered_local_hinge_gram_is_symmetric d (.inr h) s) p V
  change 0<(registeredLocalProjected d (.inr h) s 0 1)^2-
    registeredLocalProjected d (.inr h) s 0 0*registeredLocalProjected d (.inr h) s 1 1 at G
  simpa only [registered_open_local_projection_is_actual,Matrix.cons_val_zero,Matrix.cons_val_one] using G

#print axioms local_open_hinge_gap_of_negative_cell_det
#print axioms actual_height_exterior_normal_gap_positive
end
end SAQG.Causal.FacetTransport
