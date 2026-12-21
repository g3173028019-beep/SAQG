import Gravity.MaterialQuietCompactFrame
import Gravity.MaterialRaisedAcceleration

/-! The complete actual thirteen-column quiet offset Gram matrix,
including the Lorentz sign and all compact Euler/off-block modes. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology BigOperators
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1050000

def quietOffsetWeights (p : ChartParameters) (q : Spacetime) : FieldOffsets :=
  ![-1,1,1,1,(B p.S0 p.d (cx (q,0)))^2,
    2*p.κ,2*p.κ,2*p.κ,2*p.κ,1,
    p.κ*p.k^2*(1+Real.cos p.θ),p.κ/2,p.κ*(1-Real.cos p.θ)]

def actualQuietOffsetGram (p : ChartParameters) (q : Spacetime) : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i j => targetPair p.κ (actualOffsetTangent p (q,0) i)
    (actualOffsetTangent p (q,0) j)

def quietTargetDirection (p : ChartParameters) (q : Spacetime) (v : FieldOffsets) : Tangent :=
  targetVelocity (movingLaboratory p) (movingU p) (movingInv p) (offsetDirection v) (q,0)

theorem quietTargetDirection_add (p : ChartParameters) (q : Spacetime) (v w : FieldOffsets) :
    quietTargetDirection p q (v+w)=quietTargetDirection p q v+quietTargetDirection p q w :=
  by
    unfold quietTargetDirection
    have he : offsetDirection (v+w)=offsetDirection v+offsetDirection w := by
      simp [offsetDirection]
    rw [he,targetVelocity_add]

theorem actual_quiet_offset_quadratic (p : ChartParameters) (q : Spacetime) (v : FieldOffsets)
    (hκ : 0<p.κ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    targetPair p.κ (quietTargetDirection p q v) (quietTargetDirection p q v) =
      ∑ i : Fin 13, quietOffsetWeights p q i*(v i)^2 := by
  unfold targetPair quietTargetDirection
  rw [actual_quiet_lab_offset_tangent p q v h,quiet_lab_offset_pair]
  change _+normSq p.κ (targetVelocity (movingLaboratory p) (movingU p) (movingInv p)
    (offsetDirection v) (q,0)).2=_
  rw [actual_quiet_compact_offset_norm p q v hκ h]
  simp [quietOffsetWeights,Fin.sum_univ_succ]
  ring

theorem actual_quiet_offset_pair (p : ChartParameters) (q : Spacetime) (v w : FieldOffsets)
    (hκ : 0<p.κ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    targetPair p.κ (quietTargetDirection p q v) (quietTargetDirection p q w) =
      ∑ i : Fin 13, quietOffsetWeights p q i*v i*w i := by
  let L := quietTargetDirection p q
  have hh := actual_quiet_offset_quadratic p q (v+w) hκ h
  change targetPair p.κ (quietTargetDirection p q (v+w)) (quietTargetDirection p q (v+w)) =_ at hh
  rw [quietTargetDirection_add,targetPair_add_left,targetPair_add_right,targetPair_add_right,
    targetPair_symm p.κ (L w) (L v),actual_quiet_offset_quadratic p q v hκ h,
    actual_quiet_offset_quadratic p q w hκ h] at hh
  have hs : (∑ i : Fin 13, quietOffsetWeights p q i*((v+w) i)^2) =
      (∑ i : Fin 13, quietOffsetWeights p q i*(v i)^2)+
      2*(∑ i : Fin 13, quietOffsetWeights p q i*v i*w i)+
      (∑ i : Fin 13, quietOffsetWeights p q i*(w i)^2) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change quietOffsetWeights p q i*(v i+w i)^2=_
      ring
  rw [hs] at hh
  linarith

theorem exact_quiet_offset_Gram_diagonal (p : ChartParameters) (q : Spacetime)
    (hκ : 0<p.κ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    actualQuietOffsetGram p q=Matrix.diagonal (quietOffsetWeights p q) := by
  ext i j
  change targetPair p.κ (quietTargetDirection p q (fun k=>if k=i then 1 else 0))
    (quietTargetDirection p q (fun k=>if k=j then 1 else 0))=_
  rw [actual_quiet_offset_pair p q _ _ hκ h]
  by_cases hij : i=j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hi : k=i
    · subst k
      simp [hij]
    · simp [hi]

theorem exact_quiet_offset_Gram_det (p : ChartParameters) (q : Spacetime)
    (hκ : 0<p.κ)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    (actualQuietOffsetGram p q).det =
      -(B p.S0 p.d (cx (q,0)))^2*(2*p.κ)^4*
        (p.κ*p.k^2*(1+Real.cos p.θ))*(p.κ/2)*(p.κ*(1-Real.cos p.θ)) := by
  rw [exact_quiet_offset_Gram_diagonal p q hκ h,Matrix.det_diagonal]
  simp [quietOffsetWeights,Fin.prod_univ_succ]
  ring

theorem exact_quiet_offset_Gram_det_nonzero (p : ChartParameters) (q : Spacetime)
    (hκ : 0<p.κ) (hk : p.k≠0) (hθ : 0<p.θ) (hθπ : p.θ<Real.pi)
    (hRad : 0<S p.S0 (cx (q,0))^2-p.d^2)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (q,0)) :
    (actualQuietOffsetGram p q).det≠0 := by
  rw [exact_quiet_offset_Gram_det p q hκ h]
  have hB : 0<B p.S0 p.d (cx (q,0)) := Real.sqrt_pos.2 hRad
  have hct : Real.cos p.θ<1 := by
    have hp : p.θ∈Set.Icc (0:ℝ) Real.pi := ⟨hθ.le,hθπ.le⟩
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos
      (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) hp hθ
  have hcb : -1<Real.cos p.θ := by
    have hp : p.θ∈Set.Icc (0:ℝ) Real.pi := ⟨hθ.le,hθπ.le⟩
    simpa only [Real.cos_pi] using Real.strictAntiOn_cos hp
      (show Real.pi∈Set.Icc 0 Real.pi from ⟨Real.pi_pos.le,le_rfl⟩) hθπ
  have hc₁ : 0<1+Real.cos p.θ := by linarith
  have hc₂ : 0<1-Real.cos p.θ := by linarith
  have hk₂ : 0<p.k^2 := sq_pos_of_ne_zero hk
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hB.ne'))
        (pow_ne_zero 4 (mul_ne_zero (by norm_num) hκ.ne')))
        (mul_ne_zero (mul_ne_zero hκ.ne' hk₂.ne') hc₁.ne'))
      (div_ne_zero hκ.ne' (by norm_num))) (mul_ne_zero hκ.ne' hc₂.ne')

#print axioms actual_quiet_offset_quadratic
#print axioms exact_quiet_offset_Gram_diagonal
#print axioms exact_quiet_offset_Gram_det
#print axioms exact_quiet_offset_Gram_det_nonzero

end
end SAQG.Sections.Gravity.MaterialGramConnection

