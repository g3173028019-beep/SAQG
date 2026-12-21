import Gravity.MaterialActualRingAngularSeedDerivative
import Quantum.MaterialCauchyGeometry

/-! Direct physical H0 pairings in the original quiet ring. The
projected angular coefficients are computed from the original
laboratory radial part and the same compact seed derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false
open Matrix
open scoped BigOperators Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialExtrinsic SAQG.Quantum.MaterialPhaseBounds
open SAQG.Quantum.MaterialRankClosure SAQG.Quantum.MaterialCauchyControl
open SAQG.Quantum.MaterialTwelveRows (Vector SourceRange B0 meridianVector)
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.QuietMaterialReference

private theorem block_off_mul' (X Y : M3) (hX : Block X) (hY : Off Y) : Off (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : lower i=lower k
  · rw [hY k j (h.symm.trans hij),mul_zero]
  · rw [hX i k h,zero_mul]

private theorem off_block_mul' (X Y : M3) (hX : Off X) (hY : Block Y) : Off (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : lower i=lower k
  · rw [hX i k h,zero_mul]
  · rw [hY k j (fun Q=>h (hij.trans Q.symm)),mul_zero]

private theorem off_bracket_block_left (X Y : M3) (hX : Block X) (hY : Off Y) :
    Off (bracket X Y) := by
  intro i j h
  unfold bracket
  change (X*Y) i j-(Y*X) i j=0
  rw [block_off_mul' X Y hX hY i j h,off_block_mul' Y X hY hX i j h,sub_zero]

private theorem off_bracket_block_right (X Y : M3) (hX : Off X) (hY : Block Y) :
    Off (bracket X Y) := by
  intro i j h
  unfold bracket
  change (X*Y) i j-(Y*X) i j=0
  rw [off_block_mul' X Y hX hY i j h,block_off_mul' Y X hY hX i j h,sub_zero]

private theorem phase_is_block (p : Reference) :
    Block (normalizedPhaseCurrent p.d p.κ p.θ) := by
  intro i j h
  unfold normalizedPhaseCurrent phaseCurrent
  rw [Matrix.smul_apply,EulerRight_block _ _ _ _ _ i j h,smul_zero]

private theorem pair_off_block_zero (κ : ℝ) (X Y : M3) (hX : Off X) (hY : Block Y) :
    pair κ X Y=0 := by
  unfold pair
  rw [trace_block_off X Y hX hY]
  simp

def originalRingSlipAngularSeedRate (p : Reference) : Vector :=
  ⟨0,0,-2/B0 p,0,0,(-2/p.d^2:ℝ) • opVelocity J p.y⟩

def originalRingPhaseAngularSeedRate (p : Reference) : Vector :=
  ⟨0,0,0,0,0,(1/2:ℝ) • bracket (J p.y) (normalizedPhaseCurrent p.d p.κ p.θ)⟩

theorem original_actual_H0_slip_angular_pair (p : Reference) :
    SAQG.Quantum.MaterialTwelveRows.targetPair p.κ (originalRingSlipAngularSeedRate p) (H0 p) =
      (-2/B0 p)*compensatingB p+(-2/p.d^2)*originA p := by
  have Jd : Off (opVelocity J p.y) := by
    rw [show opVelocity J p.y=bracket t3 (J p.y) from (actual_J_angular_derivative p.y).deriv]
    exact off_bracket_block_left t3 (J p.y) t3_generator_block (actual_J_off p.y)
  have J0 : pair p.κ (opVelocity J p.y) (T0 p.κ)=0 :=
    pair_off_block_zero _ _ _ Jd (T0_block _)
  have Jz : pair p.κ (opVelocity J p.y) (Kz p.k p.θ)=0 :=
    pair_off_block_zero _ _ _ Jd (EulerRight_block _ _ _ _ _)
  simp only [originalRingSlipAngularSeedRate, H0, addV, meridianVector,
    SAQG.Quantum.MaterialTwelveRows.targetPair, neg_zero, zero_mul, zero_add, add_zero,
    pair_smul_left,pair_add_right,pair_smul_right,J0,Jz,mul_zero,originA,actualA]

theorem original_actual_H0_phase_angular_pair (p : Reference) :
    SAQG.Quantum.MaterialTwelveRows.targetPair p.κ (originalRingPhaseAngularSeedRate p) (H0 p) =
      actualM p.y p.κ p.d p.θ (R0 p)/2 := by
  let Jk := bracket (J p.y) (normalizedPhaseCurrent p.d p.κ p.θ)
  have off : Off Jk := off_bracket_block_right _ _ (actual_J_off p.y) (phase_is_block p)
  have J0 : pair p.κ Jk (T0 p.κ)=0 := pair_off_block_zero _ _ _ off (T0_block _)
  have Jz : pair p.κ Jk (Kz p.k p.θ)=0 := pair_off_block_zero _ _ _ off (EulerRight_block _ _ _ _ _)
  change _ = pair p.κ Jk (R0 p)/2
  simp only [originalRingPhaseAngularSeedRate, H0, addV, meridianVector,
    SAQG.Quantum.MaterialTwelveRows.targetPair, neg_zero, zero_mul, zero_add,
    pair_smul_left,pair_add_right,pair_smul_right,show pair p.κ
      (bracket (J p.y) (normalizedPhaseCurrent p.d p.κ p.θ)) (T0 p.κ)=0 from J0,
    show pair p.κ (bracket (J p.y) (normalizedPhaseCurrent p.d p.κ p.θ)) (Kz p.k p.θ)=0 from Jz,
    mul_zero]
  ring

def originalH0AngularQContribution (p : Reference) (W : Vector) : ℝ :=
  H0Q p * SAQG.Quantum.MaterialTwelveRows.targetPair p.κ W (H0 p) /
    SAQG.Quantum.MaterialTwelveRows.targetPair p.κ (H0 p) (H0 p)

theorem original_actual_H0_angular_projection_coefficients (p : Reference) (h : SourceRange p) :
    originalH0AngularQContribution p (originalRingSlipAngularSeedRate p)=physicalC1 p.S0 p.d (originA p) ∧
    originalH0AngularQContribution p (originalRingPhaseAngularSeedRate p)=
      physicalC2 p.S0 p.d (originA p) (actualM p.y p.κ p.d p.θ (R0 p)) := by
  have b2 : (B0 p)^2=p.S0^2-p.d^2 := by
    simpa [B0,B,S] using Real.sq_sqrt h.radius.le
  have b0 : B0 p≠0 := (equator_positive_radius p.S0 p.d h.radius).ne'
  have N : 0<1+p.S0^2*(originA p)^2/(B0 p)^4 := by positivity
  constructor
  · rw [originalH0AngularQContribution,original_actual_H0_slip_angular_pair,H0Q,compensatingB,
      H0_metric_norm_actual p h]
    unfold physicalC1 transverseNormSq radiusSq
    rw [←b2]
    rw [show (B0 p ^ 2)^2=(B0 p)^4 by ring]
    field_simp [b0,h.dpos.ne',N.ne']
    nlinarith only [congrArg (fun x : ℝ=>x*(2*p.S0^2*(originA p)^2)) b2]
  · rw [originalH0AngularQContribution,original_actual_H0_phase_angular_pair,H0Q,H0_metric_norm_actual p h]
    unfold physicalC2 transverseNormSq radiusSq
    rw [←b2,show (B0 p ^ 2)^2=(B0 p)^4 by ring]
    field_simp [b0,N.ne']

#print axioms original_actual_H0_slip_angular_pair
#print axioms original_actual_H0_phase_angular_pair
#print axioms original_actual_H0_angular_projection_coefficients
end SAQG.Sections.Gravity.MaterialGramConnection
