import Quantum.Section05ShiftedResolvent

/-! The literal finite block Schur response in §5.5: the compliance comes
from inverting the original coupled body, positive static mass is derived,
and every nonzero frequency has the exact two positive corrections. -/
namespace SAQG.Quantum.Section05
open Matrix
open scoped Matrix
noncomputable section
set_option maxHeartbeats 650000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def contactScalar {K : Type*} (m : K) : Matrix Unit Unit K := fun _ _=>m
def contactRow {K : Type*} (g : ι→K) : Matrix Unit ι K := fun _ i=>g i
def contactCol {K : Type*} (g : ι→K) : Matrix ι Unit K := fun i _=>g i

def contactBody (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ) : Matrix (Unit⊕ι) (Unit⊕ι) ℝ :=
  Matrix.fromBlocks (contactScalar m) (contactRow g) (contactCol g) L

def contractReference {K : Type*} [CommRing K] (g : ι→K) (A : Matrix ι ι K) : K :=
  g ⬝ᵥ (A *ᵥ g)

omit [DecidableEq ι] in
private theorem contractReference_block {K : Type*} [CommRing K] (g : ι→K) (A : Matrix ι ι K) :
    (contactRow g*A*contactCol g) () ()=contractReference g A := by
  rw [Matrix.mul_assoc]
  rfl

omit [DecidableEq ι] in
private theorem contractReference_sub {K : Type*} [CommRing K] (g : ι→K) (A B : Matrix ι ι K) :
    contractReference g (A-B)=contractReference g A-contractReference g B := by
  simp only [contractReference,Matrix.sub_mulVec,dotProduct_sub]

omit [DecidableEq ι] in
private theorem contractReference_smul {K : Type*} [CommRing K] (g : ι→K) (c : K)
    (A : Matrix ι ι K) : contractReference g (c • A)=c*contractReference g A := by
  simp only [contractReference,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

omit [DecidableEq ι] in
private theorem contractReference_complex (g : ι→ℝ) (A : Matrix ι ι ℝ) :
    contractReference (fun i=>(g i:ℂ)) (A.map Complex.ofRealHom)=((contractReference (K:=ℝ) g A:ℝ):ℂ) := by
  unfold contractReference
  change _=Complex.ofRealHom (g ⬝ᵥ (A *ᵥ g))
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact (RingHom.map_mulVec Complex.ofRealHom A g i).symm

private theorem contactScalar_inverse {K : Type*} [Field K] (a : K) :
    (contactScalar a)⁻¹=contactScalar a⁻¹ := by
  by_cases A : a=0
  · subst a
    rw [_root_.inv_zero]
    change (0:Matrix Unit Unit K)⁻¹=0
    exact Matrix.inv_zero
  apply Matrix.inv_eq_right_inv
  ext i j
  cases i
  cases j
  change ∑ _ : Unit,a*a⁻¹ = (1:Matrix Unit Unit K) () ()
  simp [A]

def contactStaticMass (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ) : ℝ :=
  m-contractReference g L⁻¹

theorem actual_contact_static_mass_positive (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) : 0<contactStaticMass m g L := by
  let A := contactScalar m
  let B := contactRow g
  let _ : Invertible L := PL.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks A B (contactCol g) L) := PH.isUnit.invertible
  let _ := Matrix.invertibleOfFromBlocks₂₂Invertible A B (contactCol g) L
  have BG : Bᴴ=contactCol g := by ext i j; simp [B,contactRow,contactCol]
  have S : (A-B*L⁻¹*Bᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ A B PL).mp (by rw [BG]; exact PH.posSemidef)
  have H : (A-B*L⁻¹*Bᴴ).PosDef := S.posDef_iff_isUnit.mpr (by
    rw [BG,← Matrix.invOf_eq_nonsing_inv]
    exact isUnit_of_invertible _)
  have J := H.diag_pos (i:=())
  rw [BG] at J
  change 0<m-(contactRow g*L⁻¹*contactCol g) () () at J
  rwa [contractReference_block] at J

def actualBlockSchur (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ) (k : ℝ) : ℂ :=
  (m:ℂ)+(k:ℂ)*Complex.I-
    contractReference (fun i=>(g i:ℂ)) (shiftedSupport L k)⁻¹

omit [Fintype ι] in
private theorem shiftedSupport_contactBody (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ) (k : ℝ) :
    shiftedSupport (contactBody m g L) k =
      Matrix.fromBlocks (contactScalar ((m:ℂ)+(k:ℂ)*Complex.I))
        (contactRow (fun i=>(g i:ℂ))) (contactCol (fun i=>(g i:ℂ))) (shiftedSupport L k) := by
  ext i j
  cases i <;> cases j <;>
    simp [shiftedSupport,contactBody,contactScalar,contactRow,contactCol,Matrix.one_apply]

theorem actual_shifted_contact_entry (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) (k : ℝ) :
    ((shiftedSupport (contactBody m g L) k)⁻¹) (Sum.inl ()) (Sum.inl ())=
      (actualBlockSchur m g L k)⁻¹ := by
  let A := contactScalar ((m:ℂ)+(k:ℂ)*Complex.I)
  let B := contactRow (fun i=>(g i:ℂ))
  let C := contactCol (fun i=>(g i:ℂ))
  let D := shiftedSupport L k
  have M : shiftedSupport (contactBody m g L) k=Matrix.fromBlocks A B C D :=
    shiftedSupport_contactBody m g L k
  have MD : IsUnit (Matrix.fromBlocks A B C D) :=
    M ▸ actual_shifted_support_isUnit _ PH k
  let _ : Invertible D := (actual_shifted_support_isUnit L PL k).invertible
  let _ : Invertible (Matrix.fromBlocks A B C D) := MD.invertible
  let _ := Matrix.invertibleOfFromBlocks₂₂Invertible A B C D
  have J := Matrix.invOf_fromBlocks₂₂_eq A B C D
  simp only [Matrix.invOf_eq_nonsing_inv] at J
  rw [M,J]
  change (A-B*D⁻¹*C)⁻¹ () ()=_
  have K : A-B*D⁻¹*C=contactScalar (actualBlockSchur m g L k) := by
    ext i j
    cases i
    cases j
    change (m:ℂ)+(k:ℂ)*Complex.I-(B*D⁻¹*C) () ()=actualBlockSchur m g L k
    rw [contractReference_block]
    rfl
  rw [K,contactScalar_inverse]
  rfl

def contactReferenceB (L : Matrix ι ι ℝ) (g : ι→ℝ) (lam : ℝ) : ℝ :=
  contractReference g (squaredSupport L lam)⁻¹

def contactReferenceC (L : Matrix ι ι ℝ) (g : ι→ℝ) (lam : ℝ) : ℝ :=
  contractReference g (L⁻¹*(squaredSupport L lam)⁻¹)

theorem actual_block_schur_re_im (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ) (PL : L.PosDef)
    (k : ℝ) :
    actualBlockSchur m g L k =
      ((contactStaticMass m g L + k^2 * contactReferenceC L g (k^2):ℝ):ℂ)+
        (k:ℂ)*Complex.I*((1+contactReferenceB L g (k^2):ℝ):ℂ) := by
  let W := (squaredSupport L (k^2))⁻¹
  let j : ℂ := (k:ℂ)*Complex.I
  let gc : ι→ℂ := fun i=>(g i:ℂ)
  have A : contractReference gc (shiftedSupport L k)⁻¹=
      ((contractReference g (L*W):ℝ):ℂ)-j*((contractReference g W:ℝ):ℂ) := by
    rw [actual_shifted_support_inverse L PL k]
    change contractReference gc ((L.map Complex.ofRealHom-j • 1)*W.map Complex.ofRealHom)=_
    rw [Matrix.sub_mul,smul_mul_assoc,Matrix.one_mul,← Matrix.map_mul,
      contractReference_sub,contractReference_smul]
    rw [contractReference_complex,contractReference_complex]
  unfold actualBlockSchur
  change (m:ℂ)+j-contractReference gc (shiftedSupport L k)⁻¹=_
  rw [A]
  have Q : L*W=L⁻¹-k^2 • (L⁻¹*W) :=
    actual_shifted_reference_alpha_identity L PL _ (sq_nonneg k)
  rw [Q,contractReference_sub,contractReference_smul]
  unfold contactStaticMass contactReferenceC contactReferenceB
  push_cast
  change (m:ℂ)+j-(((contractReference g L⁻¹:ℝ):ℂ) -
    (k:ℂ)^2*((contractReference g (L⁻¹*W):ℝ):ℂ)-j*((contractReference g W:ℝ):ℂ))=_
  ring

def actualBlockT (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ) (k : ℝ) : ℝ :=
  Complex.normSq (((shiftedSupport (contactBody m g L) k)⁻¹) (Sum.inl ()) (Sum.inl ()))

theorem actual_block_schur_inverse_compliance (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) (k : ℝ) :
    (actualBlockT m g L k)⁻¹=
      (contactStaticMass m g L+k^2*contactReferenceC L g (k^2))^2+
        k^2*(1+contactReferenceB L g (k^2))^2 := by
  rw [actualBlockT,actual_shifted_contact_entry m g L PL PH,Complex.normSq_inv,inv_inv,
    actual_block_schur_re_im m g L PL]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem actual_block_matched_static_strict (m : ℝ) (g : ι→ℝ) (L : Matrix ι ι ℝ)
    (PL : L.PosDef) (PH : (contactBody m g L).PosDef) (G : g≠0) (k : ℝ) (K : k≠0) :
    contactStaticMass m g L ^ 2+k^2<(actualBlockT m g L k)⁻¹ := by
  rw [actual_block_schur_inverse_compliance m g L PL PH]
  have M := actual_contact_static_mass_positive m g L PL PH
  have C : 0<contactReferenceC L g (k^2) := by
    have H := (actual_inverse_weight_posDef L PL _ (sq_nonneg k)).dotProduct_mulVec_pos G
    simpa [contactReferenceC,contractReference] using H
  have B : 0<contactReferenceB L g (k^2) := by
    have H := (actual_squared_support_posDef L PL _ (sq_nonneg k)).inv.dotProduct_mulVec_pos G
    simpa [contactReferenceB,contractReference] using H
  have P : contactStaticMass m g L ^ 2 ≤
      (contactStaticMass m g L+k^2*contactReferenceC L g (k^2))^2 :=
    pow_le_pow_left₀ M.le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg k) C.le)) 2
  have Q : 1 < (1+contactReferenceB L g (k^2))^2 := by nlinarith [sq_nonneg (contactReferenceB L g (k^2))]
  exact add_lt_add_of_le_of_lt P (by simpa only [mul_one] using mul_lt_mul_of_pos_left Q (sq_pos_of_ne_zero K))

#print axioms actual_contact_static_mass_positive
#print axioms actual_shifted_contact_entry
#print axioms actual_block_schur_re_im
#print axioms actual_block_schur_inverse_compliance
#print axioms actual_block_matched_static_strict

end
end SAQG.Quantum.Section05
