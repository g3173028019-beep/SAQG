import Quantum.PreparedMass

open Matrix
open scoped Matrix Kronecker
namespace SAQG.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_square_conjugation {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    (A U V : Matrix n n K) (k : K) (huv : U*V = 1) (hvu : V*U = 1) :
    ((U*A*V)^2 + k • 1).det = (A^2 + k • 1).det := by
  have hs : (U*A*V)^2 = U*A^2*V := by
    rw [pow_two, pow_two]
    calc
      U*A*V*(U*A*V) = U*A*(V*U)*A*V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hvu, Matrix.mul_one, Matrix.mul_assoc U]
  have h : (U*A*V)^2 + k • 1 = U*(A^2 + k • 1)*V := by
    rw [hs,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one,huv]
  rw [h,Matrix.det_mul,Matrix.det_mul,mul_right_comm, ← Matrix.det_mul,huv,Matrix.det_one,one_mul]

theorem original_frame_shifted_square_det (H : Matrix ι ι ℝ) (hH : H.PosDef)
    (e : ι → ℝ) (he : ∑ i, e i^2 = 1) (x a b l : ℝ) :
    let s := SpectralPort.fromSupport H hH e he
    (tensorMass H e x a b ^ 2 + l • 1).det =
      (massAt s.mass s.column x a b 0 ^ 2 + l • 1).det := by
  dsimp only
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  let A : Matrix (ι × Copy) (ι × Copy) ℝ := Uᵀ ⊗ₖ 1
  let B : Matrix (ι × Copy) (ι × Copy) ℝ := U ⊗ₖ 1
  have hAB : A*B = 1 := by
    dsimp [A,B]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, transpose_star_real,
      Unitary.coe_star_mul_self, Matrix.one_kronecker_one]
  have hBA : B*A = 1 := by
    dsimp [A,B]
    have h : U * star U = 1 := Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, transpose_star_real,
      h, Matrix.one_kronecker_one]
  have hframe : A*tensorMass H e x a b*B =
      massAt (SpectralPort.fromSupport H hH e he).mass
        (SpectralPort.fromSupport H hH e he).column x a b 0 :=
    measured_support_mass_in_frame H hH e he x a b
  rw [← hframe, det_square_conjugation _ _ _ _ hAB hBA]

private theorem map_diag {n : Type*} [DecidableEq n] (h : n → ℝ) :
    (Matrix.diagonal h).map Complex.ofRealHom = Matrix.diagonal (fun i => (h i : ℂ)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem complexify_qblock (x a b : ℝ) :
    (qblock x a b).map Complex.ofRealHom = qblock (x:ℂ) (a:ℂ) (b:ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qblock]

private theorem complexify_Gr (x a b : ℝ) :
    (Gr x a b).map Complex.ofRealHom = Gr (x:ℂ) (a:ℂ) (b:ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp [Gr, ← complexify_qblock, Matrix.map_apply]

private theorem complexify_contact (e : ι → ℝ) :
    (contactEmbed e).map Complex.ofRealHom = contactEmbed (fun i => (e i : ℂ)) := by
  ext ⟨i,c⟩ j
  by_cases h : c = j <;> simp [contactEmbed,h]

private theorem complexify_free (h : ι → ℝ) :
    (freeAt h 0).map Complex.ofRealHom = freeAt (fun i => (h i : ℂ)) 0 := by
  rw [freeAt, map_diag, freeAt]
  congr 1
  ext ⟨i,c⟩
  cases c <;> simp [grading]

private theorem complexify_massAt (h e : ι → ℝ) (x a b : ℝ) :
    (massAt h e x a b 0).map Complex.ofRealHom =
      massAt (fun i => (h i : ℂ)) (fun i => (e i : ℂ)) (x:ℂ) (a:ℂ) (b:ℂ) 0 := by
  unfold massAt
  rw [show (freeAt h 0 + contactEmbed e*Gr x a b*(contactEmbed e)ᵀ).map Complex.ofRealHom =
      (freeAt h 0).map Complex.ofRealHom +
        (contactEmbed e*Gr x a b*(contactEmbed e)ᵀ).map Complex.ofRealHom
      from Complex.ofRealHom.mapMatrix.map_add _ _]
  rw [Matrix.map_mul, Matrix.map_mul, complexify_free, complexify_Gr,
    complexify_contact]
  have ht : (contactEmbed e)ᵀ.map Complex.ofRealHom =
      ((contactEmbed e).map Complex.ofRealHom)ᵀ := rfl
  rw [ht]
  rw [complexify_contact]

private theorem complexify_shifted_square {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (l : ℝ) :
    (A^2 + l • 1).map Complex.ofRealHom = (A.map Complex.ofRealHom)^2 + (l:ℂ) • 1 := by
  have h : ((l • 1 : Matrix n n ℝ).map Complex.ofRealHom) = (l:ℂ) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc
    _ = (A^2).map Complex.ofRealHom + (l • 1 : Matrix n n ℝ).map Complex.ofRealHom :=
      Complex.ofRealHom.mapMatrix.map_add (A^2) (l • 1)
    _ = _ := by rw [Matrix.map_pow, h]

/-- Org:det in the specimen's ORIGINAL real coordinates rather than
only in the auxiliary complex diagonal support frame. For any positive
finite symmetric H, correctly normalized e and any λ≥0. -/
theorem original_frame_real_determinant (H : Matrix ι ι ℝ) (hH : H.PosDef)
    (e : ι → ℝ) (he : ∑ i, e i^2 = 1) (x a b l : ℝ) (hl : 0 ≤ l) :
    let s := SpectralPort.fromSupport H hH e he
    (tensorMass H e x a b ^ 2 + l • 1).det =
      (tensorMass H e 0 0 0 ^ 2 + l • 1).det * (1+signedNormSq x a b*s.T l)^8 := by
  let s := SpectralPort.fromSupport H hH e he
  let k := Real.sqrt l
  have hk : k^2 = l := Real.sq_sqrt hl
  dsimp only
  change (tensorMass H e x a b ^ 2 + l • 1).det = _ * (1+signedNormSq x a b*s.T l)^8
  rw [original_frame_shifted_square_det H hH e he x a b l,
    original_frame_shifted_square_det H hH e he 0 0 0 l, massAt_zero_load]
  apply Complex.ofRealHom.injective
  rw [Complex.ofRealHom.map_det, map_mul, Complex.ofRealHom.map_det,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    complexify_shifted_square, complexify_shifted_square, complexify_massAt, complexify_free]
  simpa only [hk, map_pow, Complex.ofRealHom_eq_coe] using finite_support_physical_det s x a b k

end SAQG.Quantum
