import Quantum.Section05ActualSchur
import Quantum.SupportBridge

/-! Exact bridge from the un-diagonalized §5 Schur response to the
*same* measured SpectralPort used in the determinant and work.
No eigenvalue allows an independently fitted compliance. -/
namespace SAQG.Quantum.Section05
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 780000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem shiftedSupport_frame_inverse (H : Matrix ι ι ℝ) (PH : H.PosDef) (k : ℝ) :
    let U : Matrix ι ι ℝ := PH.isHermitian.eigenvectorUnitary
    let d := PH.isHermitian.eigenvalues
    let V := U.map Complex.ofRealHom
    (shiftedSupport H k)⁻¹ =
      V*diagonal (fun i=>((d i:ℂ)+(k:ℂ)*Complex.I)⁻¹)*Vᵀ := by
  intro U d V
  let j : ℂ := (k:ℂ)*Complex.I
  have UU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self PH.isHermitian.eigenvectorUnitary
  have UU' : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.star_mul_self_of_mem PH.isHermitian.eigenvectorUnitary.property
  have VV : V*Vᵀ=1 := by
    change Complex.ofRealHom.mapMatrix U * Complex.ofRealHom.mapMatrix Uᵀ=1
    rw [← map_mul,UU,map_one]
  have VV' : Vᵀ*V=1 := by
    change Complex.ofRealHom.mapMatrix Uᵀ * Complex.ofRealHom.mapMatrix U=1
    rw [← map_mul,UU',map_one]
  have HD : Uᵀ*H*U=diagonal d := support_orthonormal_diagonalization H PH
  have D : U*diagonal d*Uᵀ=H := by
    rw [← HD]
    calc
      U*(Uᵀ*H*U)*Uᵀ=(U*Uᵀ)*H*(U*Uᵀ) := by noncomm_ring
      _=H := by rw [UU,Matrix.one_mul,Matrix.mul_one]
  have DC : V*diagonal (fun i=>(d i:ℂ))*Vᵀ=H.map Complex.ofRealHom := by
    have J := congrArg (Complex.ofRealHom.mapMatrix) D
    rw [map_mul,map_mul] at J
    have K : (Complex.ofRealHom.mapMatrix (diagonal d)) = diagonal (fun i=>(d i:ℂ)) := by
      ext x y
      by_cases E : x=y <;> simp [E]
    rw [K] at J
    exact J
  let Dp : Matrix ι ι ℂ := diagonal (fun i=>(d i:ℂ)+j)
  let Dm : Matrix ι ι ℂ := diagonal (fun i=>((d i:ℂ)+j)⁻¹)
  have DD : Dp=diagonal (fun i=>(d i:ℂ)) + j • 1 := by
    ext x y
    by_cases E : x=y <;> simp [Dp,E]
  have P : shiftedSupport H k=V*Dp*Vᵀ := by
    rw [DD,Matrix.mul_add,Matrix.add_mul,DC,mul_smul_comm,Matrix.mul_one,
      smul_mul_assoc,VV]
    rfl
  have N (i : ι) : (d i:ℂ)+j≠0 := by
    intro Z
    have R := congrArg Complex.re Z
    change ((d i:ℂ)+(k:ℂ)*Complex.I).re=(0:ℂ).re at R
    simp at R
    exact (PH.eigenvalues_pos i).ne' R
  have DD' : Dp*Dm=1 := by
    unfold Dp Dm
    rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (N i)
  apply Matrix.inv_eq_right_inv
  change shiftedSupport H k*(V*Dm*Vᵀ)=1
  rw [P]
  calc
    (V*Dp*Vᵀ)*(V*Dm*Vᵀ)=V*Dp*(Vᵀ*V)*Dm*Vᵀ := by noncomm_ring
    _=1 := by rw [VV',Matrix.mul_one,Matrix.mul_assoc V Dp Dm,DD',Matrix.mul_one,VV]

theorem actual_original_support_frequency_column (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (E : ∑ i,e i^2=1) (k : ℝ) :
    let S := SpectralPort.fromSupport H PH e E
    contractReference (fun i=>(e i:ℂ)) (shiftedSupport H k)⁻¹=
      (S.alpha (k^2):ℂ) - ((k:ℂ)*Complex.I)*(S.beta (k^2):ℂ) := by
  intro S
  let U : Matrix ι ι ℝ := PH.isHermitian.eigenvectorUnitary
  let V := U.map Complex.ofRealHom
  let eC := fun i=>(e i:ℂ)
  let cC := fun i=>(S.column i:ℂ)
  let D := diagonal (fun i=>((S.mass i:ℂ)+(k:ℂ)*Complex.I)⁻¹)
  have H' : (shiftedSupport H k)⁻¹=V*D*Vᵀ := shiftedSupport_frame_inverse H PH k
  have J : Vᵀ *ᵥ eC=cC := by
    funext i
    change ((Uᵀ.map Complex.ofRealHom) *ᵥ eC) i=Complex.ofRealHom ((Uᵀ *ᵥ e) i)
    exact (RingHom.map_mulVec Complex.ofRealHom Uᵀ e i).symm
  have W : contractReference eC (shiftedSupport H k)⁻¹=cC ⬝ᵥ (D *ᵥ cC) := by
    rw [H',contractReference,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,J]
    have X := Matrix.dotProduct_transpose_mulVec Vᵀ eC (D *ᵥ cC)
    rw [Matrix.transpose_transpose,J] at X
    simpa only [dotProduct_comm (D *ᵥ cC) cC] using X
  change contractReference eC (shiftedSupport H k)⁻¹=_
  rw [W]
  unfold SpectralPort.alpha SpectralPort.beta
  push_cast
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  change (∑ i,cC i * (D *ᵥ cC) i)=_
  refine Finset.sum_congr rfl fun i _=>?_
  have N : S.mass i^2+k^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos (S.positive i)) (sq_nonneg k)).ne'
  rw [Matrix.mulVec_diagonal]
  change (S.column i:ℂ) * (((S.mass i:ℂ)+(k:ℂ)*Complex.I)⁻¹*(S.column i:ℂ))=_
  rw [mul_comm (k:ℂ) Complex.I,reciprocal_shift _ _ N]
  unfold SpectralPort.p
  push_cast
  rw [add_comm ((k:ℂ)^2) ((S.mass i:ℂ)^2)]
  ring

theorem actual_original_support_frequency_T (H : Matrix ι ι ℝ) (PH : H.PosDef)
    (e : ι→ℝ) (E : ∑ i,e i^2=1) (k : ℝ) :
    Complex.normSq (contractReference (fun i=>(e i:ℂ)) (shiftedSupport H k)⁻¹)=
      (SpectralPort.fromSupport H PH e E).T (k^2) := by
  rw [actual_original_support_frequency_column H PH e E,Complex.normSq_apply,SpectralPort.T]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

def sourceContactColumn (ι : Type*) [DecidableEq ι] : Unit⊕ι→ℝ :=
  Pi.single (Sum.inl ()) 1

theorem source_contact_column_unit : ∑ i, sourceContactColumn ι i ^ 2=1 := by
  simp [sourceContactColumn,Pi.single_apply]

theorem actual_block_T_is_measured_port (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PH : (contactBody m g L).PosDef) (k : ℝ) :
    let S := SpectralPort.fromSupport (contactBody m g L) PH (sourceContactColumn ι)
      (source_contact_column_unit (ι:=ι))
    actualBlockT m g L k=S.T (k^2) := by
  intro S
  have Q := actual_original_support_frequency_T
    (contactBody m g L) PH (sourceContactColumn ι) (source_contact_column_unit (ι:=ι)) k
  have X : (fun i=>(sourceContactColumn ι i:ℂ)) = Pi.single (Sum.inl ()) (1:ℂ) := by
    funext i
    by_cases I : i = Sum.inl () <;> simp [sourceContactColumn,I]
  rw [X,contractReference,Matrix.mulVec_single_one,single_dotProduct,one_mul] at Q
  exact Q

theorem actual_block_measured_static_strict (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) :
    let S := SpectralPort.fromSupport (contactBody m g L) PH (sourceContactColumn ι)
      (source_contact_column_unit (ι:=ι))
    S.T 0=(contactStaticMass m g L^2)⁻¹ ∧
      ∀ lam>0,g≠0→contactStaticMass m g L^2+lam<(S.T lam)⁻¹ := by
  intro S
  have G (k : ℝ) : actualBlockT m g L k=S.T (k^2) := actual_block_T_is_measured_port m g L PH k
  constructor
  · have Z := actual_block_schur_inverse_compliance m g L PL PH 0
    rw [G 0] at Z
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at Z
    exact ((inv_inv (S.T 0)).symm.trans (congrArg Inv.inv Z))
  · intro lam P G0
    have K : Real.sqrt lam≠0 := (Real.sqrt_pos.2 P).ne'
    have Z := actual_block_matched_static_strict m g L PL PH G0 (Real.sqrt lam) K
    rwa [G,Real.sq_sqrt P.le] at Z

#print axioms actual_original_support_frequency_column
#print axioms actual_original_support_frequency_T
#print axioms source_contact_column_unit
#print axioms actual_block_T_is_measured_port
#print axioms actual_block_measured_static_strict

end
end SAQG.Quantum.Section05
