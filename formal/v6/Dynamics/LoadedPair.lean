import Dynamics.PairSpectrum
import Quantum.DynamicsBridge
import Mathlib.Algebra.Order.Star.Real

/-! The load D_c updates the same measured finite support (dsp:pair,
rev:pair, pp:resolvent). Its eigenvalues and weights are outputs, not fitted
or independently supplied. A physical choice is the two-propagator law. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralColumn (S : SpectralPort ι) (i : ι) : ℝ := Real.sqrt (S.w i)

omit [DecidableEq ι] in
theorem spectralColumn_sq (S : SpectralPort ι) (i : ι) : spectralColumn S i ^ 2 = S.w i :=
  Real.sq_sqrt (S.w_nonneg i)

omit [DecidableEq ι] in
theorem spectralColumn_unit (S : SpectralPort ι) : ∑ i, spectralColumn S i ^ 2 = 1 := by
  simp_rw [spectralColumn_sq]
  exact S.w_unit

def loadedSquaredMass (S : SpectralPort ι) (c : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => S.mass i ^ 2) + c • vecMulVec (spectralColumn S) (spectralColumn S)

theorem loaded_posDef (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    (loadedSquaredMass S c).PosDef := by
  unfold loadedSquaredMass
  apply PosDef.add_posSemidef
  · apply PosDef.diagonal
    intro i
    have := S.positive i
    positivity
  · apply PosSemidef.smul _ hc
    simpa using posSemidef_vecMulVec_self_star (spectralColumn S)

def loadedPort (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) : SpectralPort ι :=
  SpectralPort.fromSupport (loadedSquaredMass S c) (loaded_posDef S c hc)
    (spectralColumn S) (spectralColumn_unit S)

theorem loaded_gap (S : SpectralPort ι) (c δ : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i, δ ≤ S.mass i ^ 2) (i : ι) : δ ≤ (loadedPort S c hc).mass i := by
  let D := loadedSquaredMass S c
  let hD := loaded_posDef S c hc
  let U : Matrix ι ι ℝ := hD.isHermitian.eigenvectorUnitary
  have hU : Uᵀ*U = 1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self hD.isHermitian.eigenvectorUnitary
  have hdiag : Uᵀ*D*U = diagonal hD.isHermitian.eigenvalues :=
    support_orthonormal_diagonalization D hD
  have hps : (D-δ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    have hd : (diagonal (fun i => S.mass i^2-δ) : Matrix ι ι ℝ).PosSemidef :=
      PosSemidef.diagonal (fun i => sub_nonneg.2 (hg i))
    have hr : (c • vecMulVec (spectralColumn S) (spectralColumn S)).PosSemidef := by
      apply PosSemidef.smul _ hc
      simpa using posSemidef_vecMulVec_self_star (spectralColumn S)
    have he : D-δ • (1 : Matrix ι ι ℝ) =
        diagonal (fun i => S.mass i^2-δ)+c • vecMulVec (spectralColumn S) (spectralColumn S) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [D,loadedSquaredMass]
        ring
      · simp [D,loadedSquaredMass,hij]
    rw [he]
    exact hd.add hr
  have H := hps.conjTranspose_mul_mul_same U
  have hct : Uᴴ = Uᵀ := by ext i j; simp
  rw [hct,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,hU,hdiag] at H
  have he : diagonal hD.isHermitian.eigenvalues-δ • (1 : Matrix ι ι ℝ) =
      diagonal (fun j => hD.isHermitian.eigenvalues j-δ) := by
    ext j k
    by_cases hjk : j=k
    · subst k; simp
    · simp [hjk]
  rw [he] at H
  exact sub_nonneg.1 (posSemidef_diagonal_iff.1 H i)

theorem loaded_spectral_port (S : SpectralPort ι) (c l : ℝ)
    (hc : 0 ≤ c) (hl : 0 ≤ l) :
    compressedPort S.dynamics c l =
      ∑ i, (loadedPort S c hc).p i / (l+(loadedPort S c hc).mass i) := by
  let e := spectralColumn S
  let D := loadedSquaredMass S c
  let hD := loaded_posDef S c hc
  let U : Matrix ι ι ℝ := hD.isHermitian.eigenvectorUnitary
  let lam := hD.isHermitian.eigenvalues
  let r := loadedPort S c hc
  let P := S.T l
  let t := fun i => e i/(l+S.mass i^2)
  have hu : U*Uᵀ = (1 : Matrix ι ι ℝ) := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self hD.isHermitian.eigenvectorUnitary
  have hu' : Uᵀ*U = (1 : Matrix ι ι ℝ) := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self hD.isHermitian.eigenvectorUnitary
  have hlam : ∀ i, 0 < lam i := hD.eigenvalues_pos
  have hdiag : Uᵀ*D*U = diagonal lam := support_orthonormal_diagonalization D hD
  have heT : e ⬝ᵥ t = P := by
    unfold P
    rw [S.exact_positive_decomposition l hl]
    apply Finset.sum_congr rfl
    intro i _
    change e i*(e i/(l+S.mass i^2)) = _
    rw [← spectralColumn_sq S i]
    unfold e
    ring
  have hP : 0 ≤ P := by unfold P SpectralPort.T; positivity
  let den := 1+c*P
  have hden : den ≠ 0 := by unfold den; positivity
  let X := den⁻¹ • t
  let R := D+l • (1 : Matrix ι ι ℝ)
  have hsol : R *ᵥ X = e := by
    have htd : diagonal (fun i => S.mass i^2) *ᵥ t = e-l • t := by
      ext i
      have hp : 0 < l+S.mass i^2 := by have := S.positive i; positivity
      simp only [Matrix.mulVec_diagonal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,t]
      field_simp [hp.ne']
      ring
    have htr : vecMulVec e e *ᵥ t = P • e := by
      rw [Matrix.vecMulVec_mulVec,heT,op_smul_eq_smul]
    have hr : R *ᵥ t = den • e := by
      change (diagonal (fun i => S.mass i^2)+c • vecMulVec e e+l • (1 : Matrix ι ι ℝ)) *ᵥ t = _
      rw [add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,Matrix.one_mulVec,htd,htr]
      ext i
      simp [den,smul_eq_mul]
      ring
    change R *ᵥ (den⁻¹ • t) = e
    rw [Matrix.mulVec_smul,hr,smul_smul,inv_mul_cancel₀ hden,one_smul]
  have hR : Uᵀ*R*U = diagonal (fun i => lam i+l) := by
    unfold R
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu',hdiag]
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · simp [hij]
  have hproj : diagonal (fun i => lam i+l) *ᵥ (Uᵀ *ᵥ X) = Uᵀ *ᵥ e := by
    rw [← hR, Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᵀ*R) U Uᵀ,hu,Matrix.mul_one,
      ← Matrix.mulVec_mulVec,hsol]
  have hcoord (i : ι) : (Uᵀ *ᵥ X) i = r.column i/(l+lam i) := by
    have hp : 0 < l+lam i := by linarith [hlam i]
    apply (eq_div_iff hp.ne').2
    have H := congrFun hproj i
    rw [Matrix.mulVec_diagonal] at H
    change (lam i+l)*(Uᵀ *ᵥ X) i = r.column i at H
    simpa only [mul_comm, add_comm] using H
  have hportable : e ⬝ᵥ X = ∑ i, r.p i/(l+r.mass i) := by
    calc
      _ = (Uᵀ *ᵥ e) ⬝ᵥ (Uᵀ *ᵥ X) := by
        rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,hu,Matrix.one_mulVec,dotProduct_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcoord]
        change r.column i*(r.column i/(l+lam i)) = r.column i^2/(l+lam i)
        ring
  have hvalue : e ⬝ᵥ X = P/den := by
    unfold X
    rw [dotProduct_smul,heT]
    simp [smul_eq_mul,div_eq_mul_inv,mul_comm]
  unfold compressedPort
  rw [S.dynamics_T, ← hportable, hvalue]

def loadedPairMass (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) : ℝ :=
  Real.sqrt ((loadedPort S c hc).mass i)

theorem loadedPairMass_pos (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    0 < loadedPairMass S c hc i := Real.sqrt_pos.2 ((loadedPort S c hc).positive i)

theorem loadedPairMass_sq (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    loadedPairMass S c hc i ^ 2 = (loadedPort S c hc).mass i :=
  Real.sq_sqrt ((loadedPort S c hc).positive i).le

def loadedPairWeight (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι) : ℝ :=
  (loadedPort S c hc).p i * (loadedPort S c hc).p j

theorem loadedPairWeight_nonneg (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι) :
    0 ≤ loadedPairWeight S c hc i j :=
  mul_nonneg ((loadedPort S c hc).p_nonneg i) ((loadedPort S c hc).p_nonneg j)

def loadedSingleMeasure (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι) :
    PositiveShearMeasure :=
  positivePairMeasure (loadedPairMass S c hc i) (loadedPairMass S c hc j)
    (loadedPairWeight S c hc i j) (loadedPairMass_pos S c hc i) (loadedPairMass_pos S c hc j)
    (loadedPairWeight_nonneg S c hc i j)

theorem loaded_pair_gap (S : SpectralPort ι) (c δ : ℝ) (hc : 0 ≤ c)
    (hg : ∀ i, δ ≤ S.mass i ^ 2) (i j : ι) :
    4*δ ≤ (loadedPairMass S c hc i+loadedPairMass S c hc j)^2 := by
  have h1 := loaded_gap S c δ hc hg i
  have h2 := loaded_gap S c δ hc hg j
  rw [← loadedPairMass_sq] at h1 h2
  wlog h : loadedPairMass S c hc i ≤ loadedPairMass S c hc j generalizing i j
  · rw [add_comm]
    exact this j i h2 h1 (le_of_not_ge h)
  have hp := loadedPairMass_pos S c hc i
  have H : 2*loadedPairMass S c hc i ≤ loadedPairMass S c hc i+loadedPairMass S c hc j := by linarith
  nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*loadedPairMass S c hc i by positivity) H 2]

def loadedFixedMeasure (S : SpectralPort ι) (c δ : ℝ) (hc : 0 ≤ c)
    (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i ^ 2) : PositiveShearMeasure where
  mu := ∑ ij : ι×ι, (loadedSingleMeasure S c hc ij.1 ij.2).mu
  finite := by
    classical
    refine ⟨?_⟩
    rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    refine ENNReal.sum_lt_top.2 (fun ij _ => ?_)
    have H := (loadedSingleMeasure S c hc ij.1 ij.2).finite
    exact measure_lt_top _ _
  minGap := 4*δ
  gap_pos := by positivity
  gap := by
    rw [ae_finsetSum_measure_iff]
    intro ij _
    filter_upwards [(loadedSingleMeasure S c hc ij.1 ij.2).gap] with x hx
    exact le_trans (loaded_pair_gap S c δ hc hg ij.1 ij.2) hx

theorem positive_shear_response_integrable (P : PositiveShearMeasure) (z : ℝ)
    (hz : 0 ≤ z) : Integrable (fun s => s/(s+z)) P.mu := by
  have H := P.finite
  have hM : Measurable (fun s : ℝ => s/(s+z)) := by fun_prop
  refine (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable ?_
  filter_upwards [P.gap] with s hs
  have hp : 0 < s := P.gap_pos.trans_le hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ s/(s+z))]
  exact (div_le_one (by positivity)).2 (by linarith)

theorem loadedFixed_response (S : SpectralPort ι) (c δ z : ℝ) (hc : 0 ≤ c) (hd : 0 < δ)
    (hg : ∀ i, δ ≤ S.mass i^2) (hz : 0 ≤ z) :
    (loadedFixedMeasure S c δ hc hd hg).response z =
      ∑ ij : ι×ι, loadedPairWeight S c hc ij.1 ij.2 *
        (∫ u in (0:ℝ)..1, (pairParameter (loadedPairMass S c hc ij.1)
          (loadedPairMass S c hc ij.2) u+parameterFraction u*z)⁻¹) := by
  unfold PositiveShearMeasure.response
  change (∫ s, s/(s+z) ∂(∑ ij : ι×ι, (loadedSingleMeasure S c hc ij.1 ij.2).mu)) = _
  rw [integral_finsetSum_measure (fun ij _ =>
    positive_shear_response_integrable (loadedSingleMeasure S c hc ij.1 ij.2) z hz)]
  exact Finset.sum_congr rfl (fun ij _ =>
    positive_pair_response _ _ _ z (loadedPairMass_pos S c hc ij.1)
      (loadedPairMass_pos S c hc ij.2) (loadedPairWeight_nonneg S c hc ij.1 ij.2) hz)

/-- Ordinary ordered pair propagation of the actual moving-support eigenmodes:
the response is the fixed-load Stieltjes response of the constructed measure. -/
theorem loadedFixed_euclidean_shear (S : SpectralPort ι) (c δ p : ℝ)
    (hc : 0 ≤ c) (hd : 0 < δ) (hg : ∀ i, δ ≤ S.mass i^2) :
    (∫ k : ℝ×ℝ, compressedPort S.dynamics c (magSq k) *
      compressedPort S.dynamics c (magSq (k.1+p,k.2))) =
      Real.pi * (loadedFixedMeasure S c δ hc hd hg).response (p^2) := by
  let F := fun (ij : ι×ι) (k : ℝ×ℝ) => loadedPairWeight S c hc ij.1 ij.2 *
    barePair (loadedPairMass S c hc ij.1) (loadedPairMass S c hc ij.2) p k
  have hI (ij : ι×ι) : Integrable (F ij) :=
    (plane_pair_integrable _ _ _ (loadedPairMass_pos S c hc ij.1)
      (loadedPairMass_pos S c hc ij.2)).const_mul _
  have he (k : ℝ×ℝ) :
      compressedPort S.dynamics c (magSq k)*compressedPort S.dynamics c (magSq (k.1+p,k.2)) =
        ∑ ij : ι×ι, F ij k := by
    rw [loaded_spectral_port S c _ hc (by unfold magSq; positivity),
      loaded_spectral_port S c _ hc (by unfold magSq; positivity),
      Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold F barePair loadedPairWeight
    rw [loadedPairMass_sq,loadedPairMass_sq]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hI i),loadedFixed_response _ _ _ _ hc hd hg (sq_nonneg _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  unfold F
  rw [integral_const_mul,plane_pair_feynman _ _ _ (loadedPairMass_pos S c hc ij.1)
    (loadedPairMass_pos S c hc ij.2)]
  ring

#print axioms loaded_posDef
#print axioms loaded_gap
#print axioms loaded_spectral_port
#print axioms loadedFixed_euclidean_shear

end SAQG.Full.Dynamics
