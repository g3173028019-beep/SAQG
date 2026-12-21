import Foundation.JoinedGaussDefect

/-! An explicit restriction on what an isolated finite Hermitian
junction Hamiltonian can absorb: its colour current stays tangent
to a conjugacy orbit, whereas an incoming radial component cannot
be eliminated by the commutator term. -/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem FiniteJoinedColorEndpoint.internalRate_orthogonal {K : ℝ → Mat3}
    (J : FiniteJoinedColorEndpoint K) (t : ℝ) :
    cutTracePair (J.charge t) (J.internalRate t) = 0 := by
  rw [cutTracePair_comm]
  unfold FiniteJoinedColorEndpoint.internalRate
  rw [cutTracePair_comm_move]
  simp [cutTracePair,comm]

theorem joinedGaussDefect_closedEndpoint_requires_orthogonal_incoming
    {K : ℝ → Mat3} {ι : Type*} [Fintype ι] (D : ι → JoinedColorStrip K)
    (J : FiniteJoinedColorEndpoint K) (hz : ∀ t, joinedGaussDefect D J t = 0)
    (t : ℝ) (hF : J.exchange t = 0) (hExt : joinedCutExterior D t = 0)
    (hFrame : joinedCutFrameResidue D t = 0) :
    cutTracePair (J.charge t) (joinedCutIncoming D t) = 0 := by
  have h := joinedGaussDefect_zero_requires_absorption D J hz t
  have hExchange : J.exchangeRate t = 0 := by
    simp [FiniteJoinedColorEndpoint.exchangeRate,hF,endpointChargeExchange,endpointDensityExchange,
      projectTracelessColor]
  rw [hExchange,hExt,hFrame,add_zero,add_zero,add_zero] at h
  rw [← h,J.internalRate_orthogonal]

theorem joinedGaussDefect_radial_flux_requires_exchange
    {K : ℝ → Mat3} {ι : Type*} [Fintype ι] (D : ι → JoinedColorStrip K)
    (J : FiniteJoinedColorEndpoint K) (hz : ∀ t, joinedGaussDefect D J t = 0)
    (t a : ℝ) (ha : a ≠ 0) (hQ : J.charge t ≠ 0) (hExt : joinedCutExterior D t = 0)
    (hFrame : joinedCutFrameResidue D t = 0)
    (hIncoming : joinedCutIncoming D t = a • J.charge t) : J.exchange t ≠ 0 := by
  intro hF
  have h := joinedGaussDefect_closedEndpoint_requires_orthogonal_incoming D J hz t hF hExt hFrame
  rw [hIncoming,cutTracePair_smul_right] at h
  exact hQ (cutTracePair_self_zero_of_su3 (endpointColorCharge_mem_su3 J.hbar (J.state t))
    ((mul_eq_zero.mp h).resolve_left ha))

def endpointFundamentalVector0 : Mat3 := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

/-- The endpoint charge has a nonzero fundamental example, not merely
an abstract anti-Hermitian source hypothesis. -/
theorem endpointFundamentalVector0_charge_nonzero :
    endpointColorCharge 1 endpointFundamentalVector0 ≠ 0 := by
  intro h
  have hi := congrArg (fun M : Mat3 => (M 0 0).im) h
  norm_num [endpointColorCharge,endpointScale,endpointColorDensity,projectTracelessColor,
    endpointFundamentalVector0,Matrix.trace_fin_three,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.one_apply,
    Complex.mul_im,smul_eq_mul] at hi

end SAQG.Foundation.WessZumino
