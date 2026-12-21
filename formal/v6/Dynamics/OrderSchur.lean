import Dynamics.OrderVisible
import Mathlib.Analysis.Matrix.Order

/-! Positive finite Schur complement behind the manuscript's
subordinator. The jump scales are the actual positive spectrum
of a compression on v⊥ with an independent unit direction on v;
no fitted rates or root interlacing assumption is required. -/
noncomputable section
open Matrix Set Filter SAQG.Quantum
open scoped Matrix MatrixOrder
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

def schurGuideH (S : SpectralPort ι) : Mat := diagonal (fun i => S.mass i^2)
def schurGuideP (S : SpectralPort ι) : Mat := vecMulVec (spectralColumn S) (spectralColumn S)
def schurGuideQ (S : SpectralPort ι) : Mat := 1-schurGuideP S
def schurGuideR (S : SpectralPort ι) : Mat :=
  schurGuideQ S*schurGuideH S*schurGuideQ S+schurGuideP S
def schurGuideB (S : SpectralPort ι) : ι→ℝ :=
  schurGuideQ S *ᵥ (schurGuideH S *ᵥ spectralColumn S)

private theorem schurGuideP_mul_self (S : SpectralPort ι) :
    schurGuideP S*schurGuideP S=schurGuideP S := by
  have h : spectralColumn S ⬝ᵥ spectralColumn S=1 := by
    simpa only [dotProduct,pow_two] using spectralColumn_unit S
  rw [schurGuideP,vecMulVec_mul_vecMulVec,h,one_smul]

private theorem schurGuideP_Q (S : SpectralPort ι) : schurGuideP S*schurGuideQ S=0 := by
  unfold schurGuideQ
  rw [Matrix.mul_sub,mul_one,schurGuideP_mul_self,sub_self]

private theorem schurGuideQ_P (S : SpectralPort ι) : schurGuideQ S*schurGuideP S=0 := by
  unfold schurGuideQ
  rw [Matrix.sub_mul,one_mul,schurGuideP_mul_self,sub_self]

private theorem schurGuideQ_mul_self (S : SpectralPort ι) :
    schurGuideQ S*schurGuideQ S=schurGuideQ S := by
  nth_rewrite 2 [schurGuideQ]
  rw [Matrix.mul_sub,mul_one,schurGuideQ_P,sub_zero]

private theorem schurGuideQ_transpose (S : SpectralPort ι) : (schurGuideQ S)ᵀ=schurGuideQ S := by
  unfold schurGuideQ schurGuideP
  simp

private theorem schurGuideQ_column_zero (S : SpectralPort ι) :
    schurGuideQ S *ᵥ spectralColumn S=0 := by
  unfold schurGuideQ schurGuideP
  rw [Matrix.sub_mulVec,one_mulVec,spectralColumn_loadProjector,sub_self]

theorem schurGuideR_positive (S : SpectralPort ι) (d : ℝ)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hg : ∀ i, d ≤ S.mass i^2) :
    (schurGuideR S).PosDef := by
  let P := schurGuideP S
  let Q := schurGuideQ S
  let H := schurGuideH S
  have hQct : Qᴴ=Q := by
    rw [← star_eq_conjTranspose,← transpose_star_real]
    exact schurGuideQ_transpose S
  have hQ : Q.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self Q
    rw [hQct,schurGuideQ_mul_self S] at h
    exact h
  have hP : P.PosSemidef := by
    unfold P schurGuideP
    simpa using posSemidef_vecMulVec_self_star (spectralColumn S)
  have hPSD : (H-d • (1:Mat)).PosSemidef := by
    have he : H-d • (1:Mat)=diagonal (fun i => S.mass i^2-d) := by
      ext i j
      by_cases hij : i=j
      · subst j; simp [H,schurGuideH]
      · simp [H,schurGuideH,hij]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun i => sub_nonneg.2 (hg i))
  have hHQ : (Q*(H-d • (1:Mat))*Q).PosSemidef := by
    have h := hPSD.conjTranspose_mul_mul_same Q
    rwa [hQct] at h
  have hD : (d • (1:Mat)).PosDef := Matrix.PosDef.one.smul hd
  have hRest : ((1-d) • P).PosSemidef := hP.smul (sub_nonneg.2 hd₁)
  have hE : d • (1:Mat)+Q*(H-d • (1:Mat))*Q+(1-d) • P=schurGuideR S := by
    unfold schurGuideR
    change _ = Q*H*Q+P
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
      schurGuideQ_mul_self S,show schurGuideQ S=(1:Mat)-P from rfl,smul_sub,sub_smul,one_smul]
    abel
  rw [← hE]
  exact (hD.add_posSemidef hHQ).add_posSemidef hRest

/-- Ordinary finite spectral solve, with an arbitrary (not normalized)
source vector. -/
def spectralShiftSolve (R : Mat) (hR : R.PosDef) (lam : ℝ) (b : ι→ℝ) : ι→ℝ :=
  let U : Mat := hR.isHermitian.eigenvectorUnitary
  U *ᵥ (fun i => (Uᵀ *ᵥ b) i/(lam+hR.isHermitian.eigenvalues i))

theorem spectralShiftSolve_spec (R : Mat) (hR : R.PosDef) (lam : ℝ) (hlam : 0 ≤ lam) (b : ι→ℝ) :
    (R+lam • (1:Mat)) *ᵥ spectralShiftSolve R hR lam b=b := by
  let U : Mat := hR.isHermitian.eigenvectorUnitary
  let r := hR.isHermitian.eigenvalues
  let d := fun i => r i+lam
  let z := fun i => (Uᵀ *ᵥ b) i/(lam+r i)
  have hU : U*Uᵀ=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
  have hU' : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self hR.isHermitian.eigenvectorUnitary
  have hDiag : Uᵀ*R*U=diagonal r := support_orthonormal_diagonalization R hR
  have hDU : Uᵀ*(R+lam • (1:Mat))*U=diagonal d := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hU',hDiag]
    ext i j
    by_cases hij : i=j
    · subst j; simp [d]
    · simp [d,hij]
  have hz : diagonal d *ᵥ z = Uᵀ *ᵥ b := by
    funext i
    rw [Matrix.mulVec_diagonal]
    unfold d z
    have hp := add_pos_of_nonneg_of_pos hlam (hR.eigenvalues_pos i)
    change 0 < lam+r i at hp
    rw [add_comm (r i) lam]
    field_simp [hp.ne']
  have H :
    Uᵀ *ᵥ ((R+lam • (1:Mat)) *ᵥ (U *ᵥ z))=Uᵀ *ᵥ b := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hDU,hz]
  have H' := congrArg (fun q : ι→ℝ => U *ᵥ q) H
  change U *ᵥ (Uᵀ *ᵥ ((R+lam • (1:Mat)) *ᵥ (U *ᵥ z)))=U *ᵥ (Uᵀ *ᵥ b) at H'
  simp only [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] at H'
  rw [← Matrix.mul_assoc U Uᵀ ((R+lam • (1:Mat))*U),hU,Matrix.one_mul] at H'
  simpa only [Matrix.mulVec_mulVec,spectralShiftSolve] using H'

theorem spectralShiftSolve_quadratic (R : Mat) (hR : R.PosDef) (lam : ℝ) (b : ι→ℝ) :
    let U : Mat := hR.isHermitian.eigenvectorUnitary
    b ⬝ᵥ spectralShiftSolve R hR lam b =
      ∑ i, ((Uᵀ *ᵥ b) i)^2/(lam+hR.isHermitian.eigenvalues i) := by
  intro U
  unfold spectralShiftSolve
  rw [Matrix.dotProduct_mulVec]
  have hT : b ᵥ* U = Uᵀ *ᵥ b := by
    simpa only [transpose_transpose] using Matrix.vecMul_transpose Uᵀ b
  change (b ᵥ* U) ⬝ᵥ (fun i => ((Uᵀ *ᵥ b) i)/(lam+hR.isHermitian.eigenvalues i))=_
  rw [hT]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

private theorem schurGuideP_R (S : SpectralPort ι) : schurGuideP S*schurGuideR S=schurGuideP S := by
  unfold schurGuideR
  rw [Matrix.mul_add,← Matrix.mul_assoc (schurGuideP S) _ _,← Matrix.mul_assoc (schurGuideP S) _ _,
    schurGuideP_Q,zero_mul,zero_mul,schurGuideP_mul_self,zero_add]

private theorem schurGuideR_Q (S : SpectralPort ι) : schurGuideR S*schurGuideQ S =
    schurGuideQ S*schurGuideH S*schurGuideQ S := by
  unfold schurGuideR
  rw [Matrix.add_mul,Matrix.mul_assoc (schurGuideQ S*schurGuideH S) _ _,schurGuideQ_mul_self,
    schurGuideP_Q,add_zero]

private theorem schurGuideP_b (S : SpectralPort ι) : schurGuideP S *ᵥ schurGuideB S=0 := by
  unfold schurGuideB
  rw [Matrix.mulVec_mulVec,schurGuideP_Q,zero_mulVec]

private theorem schurGuideP_vec (S : SpectralPort ι) (x : ι→ℝ) :
    schurGuideP S *ᵥ x=(spectralColumn S ⬝ᵥ x) • spectralColumn S := by
  unfold schurGuideP
  rw [Matrix.vecMulVec_mulVec,op_smul_eq_smul]

theorem schurGuideB_nonzero_of_visible (S : SpectralPort ι) (hs : baseVisibleSpread S) :
    schurGuideB S ≠ 0 := by
  intro h
  let v := spectralColumn S
  let H := schurGuideH S
  change (1-schurGuideP S) *ᵥ (H *ᵥ v)=0 at h
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,schurGuideP_vec,sub_eq_zero] at h
  obtain ⟨i,j,hi,hj,hij⟩ := hs
  have hι (k : ι) (hk : 0 < S.w k) : S.mass k^2=v ⬝ᵥ (H *ᵥ v) := by
    have Hk := congrFun h k
    unfold H schurGuideH at Hk
    rw [Matrix.mulVec_diagonal] at Hk
    change S.mass k^2*v k=(v ⬝ᵥ (H *ᵥ v))*v k at Hk
    exact mul_right_cancel₀ (Real.sqrt_pos.2 hk).ne' Hk
  exact hij ((hι i hi).trans (hι j hj).symm)

private theorem schurGuide_shiftSol_orthogonal (S : SpectralPort ι)
    (hR : (schurGuideR S).PosDef) (lam : ℝ) (hlam : 0 ≤ lam) :
    let X := spectralShiftSolve (schurGuideR S) hR lam (schurGuideB S)
    schurGuideP S *ᵥ X=0 ∧ schurGuideQ S *ᵥ X=X ∧ spectralColumn S ⬝ᵥ X=0 := by
  intro X
  let P := schurGuideP S
  let Q := schurGuideQ S
  let R := schurGuideR S
  let b := schurGuideB S
  let v := spectralColumn S
  have hSol : (R+lam • (1:Mat)) *ᵥ X=b := spectralShiftSolve_spec R hR lam hlam b
  have hPX : P *ᵥ X=0 := by
    have H := congrArg (fun z : ι→ℝ => P *ᵥ z) hSol
    change P *ᵥ ((R+lam • (1:Mat)) *ᵥ X)=P *ᵥ b at H
    rw [Matrix.mulVec_mulVec,Matrix.mul_add,schurGuideP_R,Matrix.mul_smul,mul_one,schurGuideP_b] at H
    change (P+lam • P) *ᵥ X=0 at H
    have hsm : P+lam • P=(1+lam) • P := by rw [add_smul,one_smul]
    rw [hsm,Matrix.smul_mulVec] at H
    exact (smul_eq_zero.1 H).resolve_left (by linarith)
  have hQX : Q *ᵥ X=X := by
    change (1-P) *ᵥ X=X
    rw [Matrix.sub_mulVec,one_mulVec,hPX,sub_zero]
  have hD : v ⬝ᵥ X=0 := by
    rw [schurGuideP_vec] at hPX
    have hV : v≠0 := by
      intro hv
      have H := spectralColumn_unit S
      change (∑ i, v i^2)=1 at H
      rw [hv] at H
      norm_num at H
    exact (smul_eq_zero.1 hPX).resolve_right hV
  exact ⟨hPX,hQX,hD⟩

/-- The actual reciprocal port, not a candidate rational fit, equals
the Schur diagonal minus its positive companion resolvent. -/
theorem reciprocalPort_schur (S : SpectralPort ι) (hR : (schurGuideR S).PosDef) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    let H := schurGuideH S
    let v := spectralColumn S
    let b := schurGuideB S
    let X := spectralShiftSolve (schurGuideR S) hR lam b
    (portResponse S.dynamics lam)⁻¹ = lam+v ⬝ᵥ (H *ᵥ v)-b ⬝ᵥ X := by
  intro H v b X
  let P := schurGuideP S
  let Q := schurGuideQ S
  let R := schurGuideR S
  let y := fun i => v i/(lam+S.mass i^2)
  let a := v ⬝ᵥ y
  have hvv : v ⬝ᵥ v=1 := by simpa only [dotProduct,pow_two] using spectralColumn_unit S
  have hA : a = portResponse S.dynamics lam := by
    unfold a y
    rw [S.dynamics_T,S.exact_positive_decomposition lam hlam]
    apply Finset.sum_congr rfl
    intro i _
    change v i*(v i/(lam+S.mass i^2))=S.w i/(lam+S.mass i^2)
    rw [← spectralColumn_sq S i]
    change v i*(v i/(lam+S.mass i^2))=v i^2/(lam+S.mass i^2)
    ring
  have hHlam : H+lam • (1:Mat)=diagonal (fun i => lam+S.mass i^2) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [H,schurGuideH,add_comm]
    · simp [H,schurGuideH,hij]
  have hy : (H+lam • (1:Mat)) *ᵥ y=v := by
    rw [hHlam]
    funext i
    rw [Matrix.mulVec_diagonal]
    unfold y
    have hp : 0 < lam+S.mass i^2 := add_pos_of_nonneg_of_pos hlam (pow_pos (S.positive i) _)
    field_simp [hp.ne']
  have hPy : P *ᵥ y=a • v := schurGuideP_vec S y
  have hSplit : Q *ᵥ y=y-a • v := by
    change (1-P) *ᵥ y=_
    rw [Matrix.sub_mulVec,one_mulVec,hPy]
  have hQHy : Q *ᵥ (H *ᵥ y) = -(lam • (Q *ᵥ y)) := by
    have K := congrArg (fun z : ι→ℝ => Q *ᵥ z) hy
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,one_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
      schurGuideQ_column_zero] at K
    have h := congrArg (fun z : ι→ℝ => z-lam • (Q *ᵥ y)) K
    simpa only [add_sub_cancel_right,zero_sub] using h
  have hb : Q *ᵥ (H *ᵥ v)=b := rfl
  have hRY : (R+lam • (1:Mat)) *ᵥ (Q *ᵥ y)=(-a) • b := by
    rw [Matrix.mulVec_mulVec,Matrix.add_mul,Matrix.smul_mul,one_mul,schurGuideR_Q,
      Matrix.add_mulVec,Matrix.smul_mulVec]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hSplit,Matrix.mulVec_sub,
      Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul,hQHy,hb]
    rw [← hSplit,neg_smul]
    abel
  have hRX : (R+lam • (1:Mat)) *ᵥ X=b := spectralShiftSolve_spec R hR lam hlam b
  have hRY' : (R+lam • (1:Mat)) *ᵥ ((-a) • X)=(-a) • b := by rw [Matrix.mulVec_smul,hRX]
  have hRq : Q *ᵥ y=(-a) • X :=
    Matrix.mulVec_injective_of_isUnit (hR.add_posSemidef (Matrix.PosSemidef.one.smul hlam)).isUnit
      (hRY.trans hRY'.symm)
  have hySplit : y=a • v-a • X := by
    rw [hSplit,neg_smul] at hRq
    calc
      y = (y-a • v)+a • v := by abel
      _ = a • v-a • X := by rw [hRq]; abel
  obtain ⟨hPX,hQX,hvX⟩ := schurGuide_shiftSol_orthogonal S hR lam hlam
  change v ⬝ᵥ X=0 at hvX
  have hHtv : Hᵀ=H := by unfold H schurGuideH; simp
  have hQtv : Qᵀ=Q := schurGuideQ_transpose S
  have hHX : v ⬝ᵥ (H *ᵥ X)=b ⬝ᵥ X := by
    change v ⬝ᵥ (H *ᵥ X)=(Q *ᵥ (H *ᵥ v)) ⬝ᵥ X
    calc
      _ = X ⬝ᵥ (H *ᵥ v) := by
        simpa only [hHtv] using Matrix.dotProduct_transpose_mulVec H v X
      _ = (H *ᵥ v) ⬝ᵥ X := dotProduct_comm _ _
      _ = (H *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ X) := by rw [hQtv,hQX]
      _ = _ := (Matrix.dotProduct_transpose_mulVec Q _ _).trans (dotProduct_comm _ _)
  have hOne : a*(lam+v ⬝ᵥ (H *ᵥ v)-b ⬝ᵥ X)=1 := by
    have HH := congrArg (fun q : ι→ℝ => v ⬝ᵥ q) hy
    change v ⬝ᵥ ((H+lam • (1:Mat)) *ᵥ y)=v ⬝ᵥ v at HH
    rw [hvv,hySplit,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
      dotProduct_sub,dotProduct_smul,dotProduct_smul] at HH
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,
      dotProduct_smul,hvv,hvX,hHX,smul_eq_mul,mul_one,mul_zero,add_zero] at HH
    linarith only [HH,show a*(lam+v ⬝ᵥ (H *ᵥ v)-b ⬝ᵥ X) =
      a*(v ⬝ᵥ (H *ᵥ v)+lam)-a*(b ⬝ᵥ X) by ring]
  rw [← hA]
  exact inv_eq_of_mul_eq_one_right hOne

def schurJumpRate (S : SpectralPort ι) (hR : (schurGuideR S).PosDef) (i : ι) : ℝ :=
  let U : Mat := hR.isHermitian.eigenvectorUnitary
  ((Uᵀ *ᵥ schurGuideB S) i)^2/hR.isHermitian.eigenvalues i

theorem schurJumpRate_nonneg (S : SpectralPort ι) (hR : (schurGuideR S).PosDef) (i : ι) :
    0 ≤ schurJumpRate S hR i :=
  div_nonneg (sq_nonneg _) (hR.eigenvalues_pos i).le

/-- The manuscript's exact positive finite Bernstein representation.
The rates and poles come from the true compressed support. -/
theorem reciprocalPort_positive_jump_formula (S : SpectralPort ι)
    (hR : (schurGuideR S).PosDef) (lam : ℝ) (hlam : 0 ≤ lam) :
    (portResponse S.dynamics lam)⁻¹ = (portResponse S.dynamics 0)⁻¹ + lam +
      ∑ i, schurJumpRate S hR i * (lam/(lam+hR.isHermitian.eigenvalues i)) := by
  let U : Mat := hR.isHermitian.eigenvectorUnitary
  let b := schurGuideB S
  let r := hR.isHermitian.eigenvalues
  have h₁ := reciprocalPort_schur S hR lam hlam
  have h₀ := reciprocalPort_schur S hR 0 le_rfl
  simp only [spectralShiftSolve_quadratic,zero_add] at h₁ h₀
  rw [h₁,h₀]
  have H (i : ι) : (Uᵀ *ᵥ b) i^2/r i-(Uᵀ *ᵥ b) i^2/(lam+r i) =
      schurJumpRate S hR i*(lam/(lam+r i)) := by
    have hp := hR.eigenvalues_pos i
    unfold schurJumpRate U b r
    field_simp [hp.ne',(add_pos_of_nonneg_of_pos hlam hp).ne']
    ring
  rw [← Finset.sum_congr rfl (fun i _ => H i),Finset.sum_sub_distrib]
  unfold U b r
  ring

#print axioms reciprocalPort_schur
#print axioms reciprocalPort_positive_jump_formula
#print axioms schurGuideR_positive
#print axioms spectralShiftSolve_spec
#print axioms spectralShiftSolve_quadratic
end SAQG.Full.Dynamics
