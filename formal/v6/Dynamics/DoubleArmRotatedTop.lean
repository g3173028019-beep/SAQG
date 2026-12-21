import Dynamics.DoubleArmRotatedBasis

/-! Exact upper edge of the finite polarized ladder. In addition to
the low-core limit, controlling this edge permits a complete
orthonormal coordinate chart and finite energy tail estimates. -/
noncomputable section
open Matrix Polynomial
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1300000

theorem rotatedArmPoly_direction_three_top (N : ℕ) (hN : 0<N) :
    spinThreePolynomial N (rotatedArmPoly N N) = -C ((N:ℝ)/2)*rotatedArmPoly N (N-1) := by
  have e : (1-X:ℝ[X])^N=(1-X)^(N-1)*(1-X) := by
    conv_lhs => rw [show N=N-1+1 by omega,pow_succ]
  have eD : ((1-X:ℝ[X])^N).derivative=-(C (N:ℝ)*(1-X)^(N-1)) := by
    rw [derivative_pow]
    simp
  unfold spinThreePolynomial rotatedArmPoly
  simp only [Nat.sub_self,pow_zero,one_mul]
  rw [eD,e,show N-(N-1)=1 by omega,pow_one,
    show C ((N:ℝ)/2)=C (N:ℝ)*C (1/2:ℝ) by rw [← map_mul]; congr 1; ring]
  have hTwo : C (2:ℝ)=(2:ℝ[X]) := by
    calc C (2:ℝ)=C ((1:ℝ)+1) := by norm_num
         _ = 2 := by rw [map_add,map_one]; norm_num
  have hc : C (1/2:ℝ)*(2:ℝ[X])=1 := by rw [← hTwo,← map_mul]; norm_num
  linear_combination X*C (N:ℝ)*(1-X)^(N-1)*hc

theorem rotatedMagneticState_direction_three_top (N : ℕ) (hN : 0<N) :
    let i : Fin (N+1) := ⟨N,by omega⟩
    let l : Fin (N+1) := ⟨N-1,by omega⟩
    spinThree N *ᵥ rotatedMagneticState N i =
      -((hopping N (N-1)) • rotatedMagneticState N l) := by
  intro i l
  have hli : l.val+1=i.val := by change N-1+1=N; omega
  have H := (neighboring_scale_exact N l i hli).1
  have hc : C (coherentState N i)*C ((N:ℝ)/2)=C (hopping N (N-1))*C (coherentState N l) := by
    rw [← map_mul,← map_mul]
    congr 1
    change (2*hopping N (N-1))*coherentState N l = (N:ℝ)*coherentState N i at H
    linarith only [H]
  apply magneticSpinPoly_injective N
  rw [physical_spinThree_polynomial_intertwines,rotatedMagneticState_chart]
  have eMul (c : ℝ) (p : ℝ[X]) : spinThreePolynomial N (C c*p)=C c*spinThreePolynomial N p := by
    unfold spinThreePolynomial
    rw [derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  rw [eMul]
  change C (coherentState N i)*spinThreePolynomial N (rotatedArmPoly N N)=_
  rw [rotatedArmPoly_direction_three_top N hN]
  have hMap (v : State N) : magneticSpinPoly N (-v)= -magneticSpinPoly N v := by
    unfold magneticSpinPoly
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← map_neg]
    congr 1
    change (-v k)*coherentState N k=-(v k*coherentState N k)
    ring
  rw [hMap,magneticSpinPoly_smul,rotatedMagneticState_chart]
  change C (coherentState N i)*(-C ((N:ℝ)/2)*rotatedArmPoly N (N-1)) =
    -(C (hopping N (N-1))*(C (coherentState N l)*rotatedArmPoly N (N-1)))
  rw [neg_mul,mul_neg,← mul_assoc,hc]
  ring

#print axioms rotatedArmPoly_direction_three_top
#print axioms rotatedMagneticState_direction_three_top
end SAQG.Full.Dynamics.DoubleArm
