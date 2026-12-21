import Dynamics.OrderedBarePhysicalCompression

/-! The off-diagonal bare read of the genuine finite signed block.  This
is the component that equals α times the dressed spectrum, not the
undressed diagonal squared propagator. No eigenbranch differentiability
or auxiliary spectral realization is used in this calculation. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dressed_support_alpha_pos (S : SpectralPort ι) (k : ℝ) :
    0<S.alpha (k^2) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0<S.p i := by
    by_contra! h
    have hZ (j : ι) : S.p j=0 := le_antisymm (h j) (S.p_nonneg j)
    have hu := S.p_unit
    simp [hZ] at hu
  unfold SpectralPort.alpha
  have hd (j : ι) : 0<k^2+S.mass j^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg k) (pow_pos (S.positive j) 2)
  exact Finset.sum_pos' (fun j _ => div_nonneg (mul_nonneg (S.p_nonneg j)
    (S.positive j).le) (hd j).le)
    ⟨i,Finset.mem_univ _,div_pos (mul_pos hi (S.positive i)) (hd i)⟩

section Rectangular
variable {n d K : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d] [CommRing K]

/-- An explicit inverse of the actual rectangularly mounted body,
using only the inverse on its original finite input coordinates. -/
theorem signed_mount_inverse_from_port
    (F X : Matrix n n K) (E : Matrix n d K) (P : Matrix d n K)
    (C A H : Matrix d d K)
    (hX : X*F=1) (hQA : (P*X*E)*A=1) (hAQ : A*(P*X*E)=1)
    (hB : (A+C)*H=1) :
    let Z := E*C
    let R := P*X
    let T := H*A
    let Y := X-X*Z*T*R
    (F+Z*P)*Y=1 := by
  let Z := E*C
  let R := P*X
  let Q := P*X*E
  let T := H*A
  let Y := X-X*Z*T*R
  change (F+Z*P)*Y=1
  have hFX : F*X=1 := mul_eq_one_comm.mp hX
  have hM : H+Q*C*H=Q := by
    have h := congrArg (fun W : Matrix d d K => Q*W) hB
    simpa only [Matrix.mul_add,Matrix.add_mul,←Matrix.mul_assoc Q,
      show Q*A=1 from hQA,Matrix.one_mul,Matrix.mul_one] using h
  have hK : (1+R*Z)*T=1 := by
    have he : R*Z=Q*C := by simp [R,Z,Q,Matrix.mul_assoc]
    calc
      _ = (H+Q*C*H)*A := by rw [he]; simp [T,Matrix.mul_assoc,Matrix.add_mul]
      _ = 1 := by rw [hM]; exact hQA
  have hF : (F+Z*P)*X=1+Z*R := by
    simp [R,Matrix.add_mul,Matrix.mul_assoc,hFX]
  have hA : (1+Z*R)*Z=Z*(1+R*Z) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  calc
    (F+Z*P)*Y = (F+Z*P)*X - ((F+Z*P)*X)*Z*T*R := by simp [Y,Matrix.mul_sub,Matrix.mul_assoc]
    _ = (1+Z*R) - Z*((1+R*Z)*T)*R := by
      rw [hF,hA,Matrix.mul_assoc Z]
    _ = 1 := by rw [hK,Matrix.mul_one,add_sub_cancel_right]

end Rectangular

/-- The original signed two-by-two block, in the same visible coordinates
as the free physical compression. Its resolvent point is −ik. -/
def physicalDressedSignedShift (S : SpectralPort ι) (k r : ℝ) :
    Matrix (ι×Fin 2) (ι×Fin 2) ℂ :=
  diagonal (bareSignedMassEntry S k)+bareOriginalInjection S*twoPortCliffordLoad r*(bareOriginalInjection S)ᵀ

theorem physical_dressed_signed_block_inverse (S : SpectralPort ι) (k r : ℝ) :
    physicalDressedSignedShift S k r*(physicalDressedSignedShift S k r)⁻¹=1 := by
  let F := diagonal (bareSignedMassEntry S k)
  let X := bareFreeOriginalResolvent S k
  let E := bareOriginalInjection S
  let u := S.alpha (k^2)
  let v := S.beta (k^2)
  let K := twoPortInversePlusLoad u v k 0
  let H := twoPortLoaded u v k r
  let C := twoPortCliffordLoad r
  have hu : 0<u := dressed_support_alpha_pos S k
  have hX : X*F=1 := bare_free_original_inverts S k
  have hFree : Eᵀ*X*E=twoPortFree u v k := bare_original_free_compression S k
  have hAQ : K*(Eᵀ*X*E)=1 := by rw [hFree]; exact two_port_free_is_inverse u v k hu
  have hQA : (Eᵀ*X*E)*K=1 := mul_eq_one_comm.mp hAQ
  have hB : (K+C)*H=1 := by
    change (twoPortInversePlusLoad u v k 0+twoPortCliffordLoad r)*H=1
    rw [two_port_inverse_adds_clifford_load]
    exact two_port_loaded_is_inverse u v k r hu
  have hY := signed_mount_inverse_from_port F X E Eᵀ C K H hX hQA hAQ hB
  dsimp only at hY
  have hy : physicalDressedSignedShift S k r*(X-X*(E*C)*(H*K)*(Eᵀ*X))=1 := hY
  rw [Matrix.inv_eq_right_inv hy]
  exact hy

theorem physical_dressed_signed_block_compression (S : SpectralPort ι) (k r : ℝ) :
    (bareOriginalInjection S)ᵀ*(physicalDressedSignedShift S k r)⁻¹*bareOriginalInjection S=
      twoPortLoaded (S.alpha (k^2)) (S.beta (k^2)) k r := by
  exact actual_rectangular_clifford_compression (diagonal (bareSignedMassEntry S k))
    (bareFreeOriginalResolvent S k) (physicalDressedSignedShift S k r)⁻¹
    (bareOriginalInjection S) (bareOriginalInjection S)ᵀ _ _ _ _
    (dressed_support_alpha_pos S k) (bare_free_original_inverts S k)
    (physical_dressed_signed_block_inverse S k r) (bare_original_free_compression S k)

theorem physical_dressed_signed_offdiag_read (S : SpectralPort ι) (k r : ℝ) :
    (((bareOriginalInjection S)ᵀ*(physicalDressedSignedShift S k r)⁻¹*bareOriginalInjection S) 0 1).re=
      r*(S.T (k^2))/(1+r^2*S.T (k^2)) := by
  rw [physical_dressed_signed_block_compression]
  change (Complex.ofReal (r*twoPortT (S.alpha (k^2)) (S.beta (k^2)) k) /
    Complex.ofReal (1+r^2*twoPortT (S.alpha (k^2)) (S.beta (k^2)) k)).re=_
  rw [Complex.div_ofReal_re,Complex.ofReal_re]
  rfl

#print axioms signed_mount_inverse_from_port
#print axioms physical_dressed_signed_block_inverse
#print axioms physical_dressed_signed_offdiag_read
end SAQG.Full.Dynamics
