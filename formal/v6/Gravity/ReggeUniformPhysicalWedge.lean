import Gravity.ReggeUniformWedgeGram
import Gravity.ReggeIntrinsicLengthJet

/-! Exact physical normalization for the compact wedge bound. The
linear map is recovered from all ten signed edge lengths of the actual
simplex. Its norm is bounded by scale ratio, shape inverse and the
chosen tangent/ray representatives, without dependence on mesh size. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter Metric AffineStar SimplexStokes
open scoped BigOperators Topology ContDiff
noncomputable section

abbrev PhysicalWedgeEdgeData := Vtx→Vtx→ℝ

set_option maxHeartbeats 1100000

def edgeScalar (i j : Vtx) : PhysicalWedgeEdgeData→L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Vtx→ℝ)→L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : PhysicalWedgeEdgeData→L[ℝ] (Vtx→ℝ))

def edgePolar (i j : Fin 4) : PhysicalWedgeEdgeData→L[ℝ] ℝ :=
  (1/2:ℝ) • (edgeScalar none (some i)+edgeScalar none (some j)-edgeScalar (some i) (some j))

theorem edgePolar_apply (l : PhysicalWedgeEdgeData) (i j : Fin 4) :
    edgePolar i j l=(l none (some i)+l none (some j)-l (some i) (some j))/2 := by
  change (1/2:ℝ)*(l none (some i)+l none (some j)-l (some i) (some j))=_
  ring

theorem edgePolar_norm_bound (l : PhysicalWedgeEdgeData) (i j : Fin 4) :
    ‖edgePolar i j l‖≤(3/2)*‖l‖ := by
  rw [edgePolar_apply,norm_div]
  have H (r s : Vtx) : ‖l r s‖≤‖l‖ := (norm_le_pi_norm (l r) s).trans (norm_le_pi_norm l r)
  have T := (norm_sub_le (l none (some i)+l none (some j)) (l (some i) (some j))).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [show ‖(2:ℝ)‖=2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  linarith only [T, H none (some i), H none (some j), H (some i) (some j)]

def wedgeRecoveredEntry (S : AffineCell) (a : ℝ) (x y : Coord) : PhysicalWedgeEdgeData→L[ℝ] ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4,
    ((a*S.directionCoeffs x i)*(a*S.directionCoeffs y j)) • edgePolar i j

theorem wedgeRecoveredEntry_apply (S : AffineCell) (a : ℝ) (x y : Coord) (l : PhysicalWedgeEdgeData) :
    wedgeRecoveredEntry S a x y l=metricFromSquaredEdges S (a^2 • l) x y := by
  unfold wedgeRecoveredEntry metricFromSquaredEdges
  change (∑ i : Fin 4,∑ j : Fin 4,
    ((a*S.directionCoeffs x i)*(a*S.directionCoeffs y j)) • edgePolar i j :
      PhysicalWedgeEdgeData→L[ℝ] ℝ).toLinearMap l=_
  simp only [ContinuousLinearMap.toLinearMap_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ((a*S.directionCoeffs x i)*(a*S.directionCoeffs y j))*edgePolar i j l=
    (a^2*l none (some i)+a^2*l none (some j)-a^2*l (some i) (some j))/2*
      S.directionCoeffs x i*S.directionCoeffs y j
  rw [edgePolar_apply]
  ring

theorem wedgeRecoveredEntry_norm_bound (S : AffineCell) (a C : ℝ) (x y : Coord) (l : PhysicalWedgeEdgeData)
    (hC : 0≤C) (hx : ∀ i,‖a*S.directionCoeffs x i‖≤C)
    (hy : ∀ j,‖a*S.directionCoeffs y j‖≤C) :
    ‖wedgeRecoveredEntry S a x y l‖≤24*C^2*‖l‖ := by
  change ‖(∑ i : Fin 4,∑ j : Fin 4,
    ((a*S.directionCoeffs x i)*(a*S.directionCoeffs y j)) • edgePolar i j :
      PhysicalWedgeEdgeData→L[ℝ] ℝ).toLinearMap l‖≤_
  simp only [ContinuousLinearMap.toLinearMap_sum,LinearMap.sum_apply]
  calc
    _ ≤ ∑ i : Fin 4,∑ j : Fin 4,(C*C)*((3/2)*‖l‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      change ‖((a*S.directionCoeffs x i)*(a*S.directionCoeffs y j))*edgePolar i j l‖≤_
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hx i) (hy j) (norm_nonneg _) hC)
        (edgePolar_norm_bound l i j) (norm_nonneg _) (mul_nonneg hC hC)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

def normalizedPhysicalGram (S : AffineCell) (a : ℝ) (w : Fin 4→Coord) : PhysicalWedgeEdgeData→L[ℝ] WedgeGram :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => wedgeRecoveredEntry S a (w i) (w j)

theorem normalizedPhysicalGram_apply (S : AffineCell) (a : ℝ) (w : Fin 4→Coord)
    (l : PhysicalWedgeEdgeData) (i j : Fin 4) :
    normalizedPhysicalGram S a w l i j=metricFromSquaredEdges S (a^2 • l) (w i) (w j) :=
  wedgeRecoveredEntry_apply S a (w i) (w j) l

theorem normalizedPhysicalGram_norm (S : AffineCell) (a C : ℝ) (w : Fin 4→Coord)
    (hC : 0≤C) (hw : ∀ i j,‖a*S.directionCoeffs (w i) j‖≤C) :
    ‖normalizedPhysicalGram S a w‖≤24*C^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro l
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  exact wedgeRecoveredEntry_norm_bound S a C (w i) (w j) l hC (hw i) (hw j)

theorem normalizedDirectionCoeff_bound (S : AffineCell) (a A C W : ℝ)
    (ha : 0≤a) (hS : 0<S.h) (hA : 0≤A) (hC : 0≤C)
    (hratio : a/S.h≤A) (hShape : ‖(S.frame.symm : Coord→L[ℝ] Coord)‖≤C)
    (w : Coord) (hw : ‖w‖≤W) (j : Fin 4) :
    ‖a*S.directionCoeffs w j‖≤A*C*W := by
  have h := (norm_le_pi_norm (S.frame.symm w) j).trans
    (((S.frame.symm : Coord→L[ℝ] Coord).le_opNorm w).trans (mul_le_mul hShape hw (norm_nonneg _) hC))
  unfold AffineCell.directionCoeffs
  rw [show a*(S.frame.symm w j/S.h)=(a/S.h)*S.frame.symm w j by ring,norm_mul,
    Real.norm_of_nonneg (div_nonneg ha hS.le)]
  exact (mul_le_mul hratio h (norm_nonneg _) hA).trans_eq (by ring)

theorem scalarSchur_rescale_tangent (k A B C U V X Y Q : ℝ) (hk : k≠0) :
    scalarSchur (k^2*A) (k^2*B) (k^2*C) (k*U) (k*V) (k*X) (k*Y) Q=
      scalarSchur A B C U V X Y Q := by
  unfold scalarSchur
  have hd : (k^2*A)*(k^2*C)-(k^2*B)^2=k^4*(A*C-B^2) := by ring
  have hn : (k^2*C)*(k*U)*(k*X)-(k^2*B)*((k*U)*(k*Y)+(k*V)*(k*X))+
      (k^2*A)*(k*V)*(k*Y)=k^4*(C*U*X-B*(U*Y+V*X)+A*V*Y) := by ring
  rw [hd,hn,mul_div_mul_left _ _ (pow_ne_zero _ hk)]

def normalizedWedgeFrame (P : PhysicalNormalPlane) (a : ℝ) (u v : NVec ℝ) : Fin 4→Coord :=
  ![a⁻¹ • P.triangle.tangent (refAxis 0),a⁻¹ • P.triangle.tangent (refAxis 1),P.physical u,P.physical v]

theorem metricFromSquaredEdges_smul_left (S : AffineCell) (l : PhysicalWedgeEdgeData) (c : ℝ) (x y : Coord) :
    metricFromSquaredEdges S l (c • x) y=c*metricFromSquaredEdges S l x y := by
  have H (i : Fin 4) : S.directionCoeffs (c • x) i=c*S.directionCoeffs x i := by
    unfold AffineCell.directionCoeffs
    rw [map_smul]
    change (c*S.frame.symm x i)/S.h=_
    ring
  simp only [metricFromSquaredEdges,H,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem metricFromSquaredEdges_smul_right (S : AffineCell) (l : PhysicalWedgeEdgeData) (c : ℝ) (x y : Coord) :
    metricFromSquaredEdges S l x (c • y)=c*metricFromSquaredEdges S l x y := by
  have H (j : Fin 4) : S.directionCoeffs (c • y) j=c*S.directionCoeffs y j := by
    unfold AffineCell.directionCoeffs
    rw [map_smul]
    change (c*S.frame.symm y j)/S.h=_
    ring
  simp only [metricFromSquaredEdges,H,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem wedgeScalarSchur_matches_physical (A B C U V X Y Q : ℝ) :
    wedgeScalarSchur A B C U V X Y Q=scalarSchur A B C U V X Y Q := rfl

theorem wedgePacketAngle_matches_physical (pos : Bool) (z : WedgePacket) :
    wedgePacketAngle pos z=SignedGramAngle.signedAngle pos z.1 z.2.1 z.2.2 := rfl


theorem actual_wedge_eq_universal (P : PhysicalNormalPlane) (S : AffineCell) (a : ℝ) (ha : a≠0)
    (u v : NVec ℝ) (pos : Bool) :
    (fun l : PhysicalWedgeEdgeData => P.actualEdgeWedge S (a^2 • l) pos u v)=
      wedgeUniversal pos ∘ normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) := by
  funext l
  have hFrame0 : normalizedWedgeFrame P a u v 0=a⁻¹ • P.triangle.tangent (refAxis 0) := rfl
  have hFrame1 : normalizedWedgeFrame P a u v 1=a⁻¹ • P.triangle.tangent (refAxis 1) := rfl
  have hFrame2 : normalizedWedgeFrame P a u v 2=P.physical u := rfl
  have hFrame3 : normalizedWedgeFrame P a u v 3=P.physical v := rfl
  simp only [Function.comp_apply,wedgeUniversal,wedgePacketAngle_matches_physical,wedgeNormalPacket,wedgeSchur,
    wedgeScalarSchur_matches_physical,
    normalizedPhysicalGram_apply,hFrame0,hFrame1,hFrame2,hFrame3,
    metricFromSquaredEdges_smul_left,metricFromSquaredEdges_smul_right,←mul_assoc,←pow_two]
  rw [scalarSchur_rescale_tangent _ _ _ _ _ _ _ _ _ (inv_ne_zero ha),
    scalarSchur_rescale_tangent _ _ _ _ _ _ _ _ _ (inv_ne_zero ha),
    scalarSchur_rescale_tangent _ _ _ _ _ _ _ _ _ (inv_ne_zero ha)]
  rfl

theorem physical_normalized_wedges_uniform (C μ A : ℝ) (hμ : 0<μ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ j : ℕ, ∃ B : ℝ, 0≤B ∧
      ∀ (P : PhysicalNormalPlane) (S : AffineCell) (a : ℝ) (u v : NVec ℝ)
        (l : PhysicalWedgeEdgeData) (pos : Bool), a≠0 →
        (∀ i k,‖a*S.directionCoeffs (normalizedWedgeFrame P a u v i) k‖≤A) →
        0≤A →
        normalizedPhysicalGram S a (normalizedWedgeFrame P a u v) l∈
          cthickening δ (compactWedgeClass C μ) →
        ‖iteratedFDeriv ℝ j (fun y : PhysicalWedgeEdgeData => P.actualEdgeWedge S (a^2 • y) pos u v) l‖≤B := by
  obtain ⟨δ₀,h₀,hS₀,hB₀⟩ := compactWedgeClass_uniform_ambient C μ hμ false
  obtain ⟨δ₁,h₁,hS₁,hB₁⟩ := compactWedgeClass_uniform_ambient C μ hμ true
  refine ⟨min δ₀ δ₁,lt_min h₀ h₁,?_⟩
  intro j
  obtain ⟨B₀,hB₀pos,hb₀⟩ := hB₀ j
  obtain ⟨B₁,hB₁pos,hb₁⟩ := hB₁ j
  refine ⟨max B₀ B₁*(24*A^2)^j,
    mul_nonneg (hB₀pos.trans (le_max_left _ _)) (pow_nonneg (by positivity) _),?_⟩
  intro P S a u v l pos ha hcoef hA hl
  let L := normalizedPhysicalGram S a (normalizedWedgeFrame P a u v)
  have hL := normalizedPhysicalGram_norm S a A (normalizedWedgeFrame P a u v) hA hcoef
  rw [actual_wedge_eq_universal P S a ha u v pos]
  cases pos
  · have h₀' : L l∈cthickening δ₀ (compactWedgeClass C μ) :=
      (cthickening_mono (min_le_left _ _) _) hl
    exact wedgeUniversal_iteratedFDeriv_bound L false l j (hS₀ h₀')
      (max B₀ B₁) (24*A^2) ((hb₀ _ h₀').trans (le_max_left _ _)) hL
  · have h₁' : L l∈cthickening δ₁ (compactWedgeClass C μ) :=
      (cthickening_mono (min_le_right _ _) _) hl
    exact wedgeUniversal_iteratedFDeriv_bound L true l j (hS₁ h₁')
      (max B₀ B₁) (24*A^2) ((hb₁ _ h₁').trans (le_max_right _ _)) hL

/-- A physical length-space error cannot leave the common Gram tube
when its explicitly propagated size is below the tube radius. This
supplies all straight Taylor intermediate points, not only both ends. -/
theorem physical_normalized_length_segment_in_GramTube
    (L : PhysicalWedgeEdgeData→L[ℝ] WedgeGram) (base d : PhysicalWedgeEdgeData) (C μ δ A : ℝ)
    (hA : 0≤A) (hL : ‖L‖≤A) (hb : L base∈compactWedgeClass C μ)
    (small : A*‖d‖≤δ) :
    ∀ t∈Icc (0:ℝ) 1,L (base+t • d)∈cthickening δ (compactWedgeClass C μ) := by
  intro t ht
  apply mem_cthickening_of_dist_le _ (L base) _ _ hb
  rw [dist_eq_norm,map_add,add_sub_cancel_left]
  refine ((L.le_opNorm _).trans ?_).trans small
  exact mul_le_mul hL (by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg d) ht.2) (norm_nonneg _) hA


#print axioms normalizedPhysicalGram_norm
#print axioms actual_wedge_eq_universal
#print axioms physical_normalized_wedges_uniform
#print axioms physical_normalized_length_segment_in_GramTube
end
end SAQG.Sections.Gravity.ReggeInterpolation
