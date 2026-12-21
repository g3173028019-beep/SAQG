import Dynamics.LoadedSecular

/-! Locate the first loaded mode and exclude higher pairs by actual
Hermitian Rayleigh bounds and the positive rank-one loading. The
eigenframe is the one of the same physical spectral port. -/
namespace SAQG.Full.Dynamics.LowestLoadedRayleigh
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular Matrix Filter Set
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def frameCoord (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (y : ι → ℝ) : ι → ℝ :=
  ((loaded_posDef S c hc).isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ y

def energy (S : SpectralPort ι) (c : ℝ) (y : ι → ℝ) : ℝ :=
  y ⬝ᵥ (loadedSquaredMass S c *ᵥ y)

private theorem eig_mul (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    loadedSquaredMass S c *ᵥ eigenVec S c hc i = ((loadedPort S c hc).mass i) • eigenVec S c hc i := by
  unfold eigenVec
  rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
  exact (loaded_posDef S c hc).isHermitian.mulVec_eigenvectorBasis i

theorem energy_loaded_mode (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    energy S c (eigenVec S c hc i) = (loadedPort S c hc).mass i := by
  rw [energy,eig_mul,dotProduct_smul,eigenVec_orthogonal,ite_eq_left rfl,smul_eq_mul,mul_one]

theorem frameCoord_apply (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (y : ι → ℝ) (i : ι) :
    frameCoord S c hc y i = eigenVec S c hc i ⬝ᵥ y := rfl

theorem frameCoord_dot (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (y z : ι → ℝ) :
    frameCoord S c hc y ⬝ᵥ frameCoord S c hc z = y ⬝ᵥ z := by
  let U : Matrix ι ι ℝ := (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hU : U*Uᵀ = 1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  change (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ z) = _
  rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  exact dotProduct_comm _ _

theorem energy_spectral (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (y : ι → ℝ) :
    energy S c y = ∑ i, (loadedPort S c hc).mass i*(frameCoord S c hc y i)^2 := by
  let U : Matrix ι ι ℝ := (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  let D := loadedSquaredMass S c
  let m := (loadedPort S c hc).mass
  have hU : U*Uᵀ = 1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self (loaded_posDef S c hc).isHermitian.eigenvectorUnitary
  have hd : Uᵀ*D*U = diagonal m := support_orthonormal_diagonalization D (loaded_posDef S c hc)
  have h : Uᵀ*D = diagonal m*Uᵀ := by
    rw [← hd,Matrix.mul_assoc (Uᵀ*D) U Uᵀ,hU,Matrix.mul_one]
  unfold energy
  rw [← frameCoord_dot S c hc y (D *ᵥ y)]
  change (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ (D *ᵥ y)) = _
  rw [Matrix.mulVec_mulVec,h,← Matrix.mulVec_mulVec]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change (Uᵀ *ᵥ y) i*(diagonal m *ᵥ (Uᵀ *ᵥ y)) i = m i*((Uᵀ *ᵥ y) i)^2
  rw [Matrix.mulVec_diagonal]
  ring

theorem energy_monotone (S : SpectralPort ι) (c d : ℝ) (hcd : c ≤ d) (y : ι → ℝ) :
    energy S c y ≤ energy S d y := by
  let α := spectralColumn S ⬝ᵥ y
  have hΔ : loadedSquaredMass S d-loadedSquaredMass S c =
      (d-c) • vecMulVec (spectralColumn S) (spectralColumn S) := by
    unfold loadedSquaredMass
    rw [add_sub_add_left_eq_sub,sub_smul]
  have hh : energy S d y-energy S c y = (d-c)*α^2 := by
    unfold energy
    rw [← dotProduct_sub,← Matrix.sub_mulVec,hΔ,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,
      op_smul_eq_smul,dotProduct_smul,dotProduct_smul,dotProduct_comm y,smul_eq_mul,smul_eq_mul]
    change (d-c)*(α*α) = _
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hcd) (sq_nonneg α)]

theorem spectral_lower_for_vector (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c)
    (y : ι → ℝ) (a : ℝ)
    (h : ∀ i, a ≤ (loadedPort S c hc).mass i ∨ frameCoord S c hc y i = 0) :
    a*(y ⬝ᵥ y) ≤ energy S c y := by
  rw [energy_spectral,← frameCoord_dot S c hc y y]
  unfold dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change a*(frameCoord S c hc y i*frameCoord S c hc y i) ≤
    (loadedPort S c hc).mass i*(frameCoord S c hc y i)^2
  rw [← pow_two]
  rcases h i with hl|hz
  · exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
  · simp [hz]

variable [Nonempty ι]

def firstIndex (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) : ι :=
  Classical.choose (Finset.exists_min_image Finset.univ (loadedPort S c hc).mass Finset.univ_nonempty)

theorem firstIndex_min (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i : ι) :
    (loadedPort S c hc).mass (firstIndex S c hc) ≤ (loadedPort S c hc).mass i :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ (loadedPort S c hc).mass
    Finset.univ_nonempty)).2 i (Finset.mem_univ i)

def lowest (S : SpectralPort ι) (c : ℝ) : ℝ :=
  let r := max c 0
  (loadedPort S r (le_max_right c 0)).mass (firstIndex S r (le_max_right c 0))

theorem lowest_eq (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) :
    lowest S c = (loadedPort S c hc).mass (firstIndex S c hc) := by
  unfold lowest
  simp [max_eq_left hc]

theorem lowest_monotone (S : SpectralPort ι) {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    lowest S c ≤ lowest S d := by
  have hd : 0 ≤ d := hc.trans hcd
  let j := firstIndex S d hd
  let y := eigenVec S d hd j
  have hnorm : y ⬝ᵥ y = 1 := by simpa [y] using eigenVec_orthogonal S d hd j j
  have h := spectral_lower_for_vector S c hc y (lowest S c)
    (fun i => Or.inl (by rw [lowest_eq S c hc]; exact firstIndex_min S c hc i))
  rw [hnorm,mul_one] at h
  calc
    _ ≤ energy S c y := h
    _ ≤ energy S d y := energy_monotone S c d hcd y
    _ = _ := by rw [energy_loaded_mode S d hd j,lowest_eq S d hd]

/-- Exact literal first two unloaded levels; labels need not be the
indices used by the diagonalization at any loaded value. -/
structure BaseFirstTwo (S : SpectralPort ι) where
  first : ι
  second : ι
  different : first ≠ second
  strictly_first : ∀ i, i ≠ first → baseGap S first < baseGap S i
  second_le : ∀ i, i ≠ first → baseGap S second ≤ baseGap S i

theorem basal_floor (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) (hc : 0 ≤ c) :
    baseGap S B.first ≤ lowest S c := by
  rw [lowest_eq S c hc]
  apply loaded_gap
  intro i
  change baseGap S B.first ≤ baseGap S i
  by_cases h : i = B.first
  · simp [h]
  · exact (B.strictly_first i h).le

theorem zero_load_first (S : SpectralPort ι) (B : BaseFirstTwo S) :
    lowest S 0 = baseGap S B.first := by
  apply le_antisymm _ (basal_floor S B 0 le_rfl)
  let y : ι → ℝ := Pi.single B.first 1
  have hy : y ⬝ᵥ y = 1 := by simp [y]
  have h := spectral_lower_for_vector S 0 le_rfl y (lowest S 0)
    (fun i => Or.inl (by rw [lowest_eq S 0 le_rfl]; exact firstIndex_min S 0 le_rfl i))
  rw [hy,mul_one] at h
  have hD : loadedSquaredMass S 0 *ᵥ y = (baseGap S B.first) • y := by
    unfold loadedSquaredMass
    simp only [zero_smul,add_zero]
    funext i
    by_cases hi : i=B.first <;> simp [hi,y,baseGap]
  unfold energy at h
  rw [hD,dotProduct_smul,hy,smul_eq_mul,mul_one] at h
  exact h

/-- Actual positive-load lowest eigenvalue is isolated in the first
unloaded gap. The strict upper bound uses the physical two-coordinate
trial vector orthogonal to the load port. -/
theorem lowest_in_first_gap (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ)
    (hc : 0 < c) (hv : ∀ j, 0 < S.w j) (hd : Function.Injective (baseGap S)) :
    lowest S c ∈ Ioo (baseGap S B.first) (baseGap S B.second) := by
  refine ⟨(basal_floor S B c hc.le).lt_of_ne ?_,?_⟩
  · rw [lowest_eq S c hc.le]
    exact (loaded_eigenvalue_avoids_base S c hc hv hd _ _).symm
  · by_contra! h
    let e := spectralColumn S
    let d := baseGap S B.second
    let y : ι → ℝ := Pi.single B.first (e B.second)-Pi.single B.second (e B.first)
    have hOrth : e ⬝ᵥ y = 0 := by
      unfold y
      rw [dotProduct_sub,dotProduct_single,dotProduct_single]
      ring
    have hDF : loadedSquaredMass S c *ᵥ y-d • y =
        Pi.single B.first ((baseGap S B.first-d)*e B.second) := by
      unfold loadedSquaredMass
      change (diagonal (fun i => S.mass i^2)+c • vecMulVec e e)*ᵥ y-d • y = _
      rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,
        op_smul_eq_smul,hOrth,zero_smul,smul_zero,add_zero]
      funext i
      rw [Pi.sub_apply,Matrix.mulVec_diagonal]
      by_cases hi : i=B.first
      · subst i
        simp [y,baseGap,B.different,smul_eq_mul]
        ring
      · by_cases hj : i=B.second
        · subst i
          simp [y,d,baseGap,B.different.symm,smul_eq_mul]
        · simp [y,hi,hj]
    have hObs := spectral_lower_for_vector S c hc.le y d
      (fun i => Or.inl (h.trans (by rw [lowest_eq S c hc.le]; exact firstIndex_min S c hc.le i)))
    have hSub := congrArg (fun w : ι → ℝ => y ⬝ᵥ w) hDF
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,dotProduct_single] at hSub
    have hy1 : y B.first = e B.second := by simp [y,B.different]
    rw [hy1] at hSub
    have hneg : baseGap S B.first-d < 0 := sub_neg.mpr (B.strictly_first B.second B.different.symm)
    have he : 0 < e B.second := Real.sqrt_pos.mpr (hv _)
    have hN : e B.second*((baseGap S B.first-d)*e B.second) < 0 :=
      mul_neg_of_pos_of_neg he (mul_neg_of_neg_of_pos hneg he)
    unfold energy at hObs
    linarith

omit [Nonempty ι] in
/-- Exact monotone Rayleigh difference, with the unchanged measured
port overlap. -/
theorem energy_difference (S : SpectralPort ι) (c d : ℝ) (y : ι → ℝ) :
    energy S d y-energy S c y = (d-c)*(spectralColumn S ⬝ᵥ y)^2 := by
  let a := spectralColumn S ⬝ᵥ y
  have hΔ : loadedSquaredMass S d-loadedSquaredMass S c =
      (d-c) • vecMulVec (spectralColumn S) (spectralColumn S) := by
    unfold loadedSquaredMass
    rw [add_sub_add_left_eq_sub,sub_smul]
  unfold energy
  rw [← dotProduct_sub,← Matrix.sub_mulVec,hΔ,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,
      op_smul_eq_smul,dotProduct_smul,dotProduct_smul,dotProduct_comm y,smul_eq_mul,smul_eq_mul]
  change (d-c)*(a*a) = (d-c)*a^2
  ring

/-- Lipschitz continuity of the actual minimum load eigenvalue follows
from the Rayleigh bound and projector normalization, including at zero. -/
theorem lowest_lip_domain (S : SpectralPort ι) :
    LipschitzOnWith 1 (lowest S) (Ici (0:ℝ)) := by
  have hUpper (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) :
      lowest S d-lowest S c ≤ d-c := by
    have hd : 0 ≤ d := hc.trans hcd
    let i := firstIndex S c hc
    let u := eigenVec S c hc i
    have hNorm : u ⬝ᵥ u = 1 := by simp [u,eigenVec_orthogonal]
    have hf := spectral_lower_for_vector S d hd u (lowest S d)
      (fun j => Or.inl (by rw [lowest_eq S d hd]; exact firstIndex_min S d hd j))
    rw [hNorm,mul_one] at hf
    have hW : (spectralColumn S ⬝ᵥ u)^2 ≤ 1 := by
      rw [← loaded_weight_overlap S c hc i]
      rw [← (loadedPort S c hc).p_unit]
      exact Finset.single_le_sum (fun j _ => (loadedPort S c hc).p_nonneg j) (Finset.mem_univ i)
    have he := energy_difference S c d u
    have hh := mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr hcd)
    have hfc : energy S c u = lowest S c := by
      rw [energy_loaded_mode S c hc i,lowest_eq S c hc]
    rw [hfc] at he
    linarith
  apply LipschitzOnWith.of_dist_le_mul
  intro c hc d hd
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total c d with hcd|hdc
  · rw [abs_of_nonpos (sub_nonpos.mpr (lowest_monotone S hc hcd)),abs_of_nonpos (sub_nonpos.mpr hcd),
      neg_sub,neg_sub]
    exact hUpper c d hc hcd
  · rw [abs_of_nonneg (sub_nonneg.mpr (lowest_monotone S hd hdc)),abs_of_nonneg (sub_nonneg.mpr hdc)]
    exact hUpper d c hd hdc

omit [Nonempty ι] in
private theorem energy_two_modes (S : SpectralPort ι) (c : ℝ) (hc : 0 ≤ c) (i j : ι)
    (hij : i ≠ j) (a b : ℝ) :
    let u := a • eigenVec S c hc i+b • eigenVec S c hc j
    u ⬝ᵥ u = a^2+b^2 ∧
    energy S c u = a^2*(loadedPort S c hc).mass i+b^2*(loadedPort S c hc).mass j := by
  dsimp only
  constructor
  · simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,eigenVec_orthogonal,
      ite_true,ite_eq_right hij,ite_eq_right hij.symm,smul_eq_mul]
    ring
  · unfold energy
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,eig_mul,eig_mul]
    simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,eigenVec_orthogonal,
      ite_true,ite_eq_right hij,ite_eq_right hij.symm,smul_eq_mul]
    ring

/-- Genuine second-level exclusion for the loaded pair cut: a non-first
eigenvalue at c≥x cannot fall below the actual second eigenvalue at x.
The comparison uses the old first-mode perpendicular hyperplane. -/
theorem loaded_nonfirst_ge_base_second (S : SpectralPort ι) {x c : ℝ}
    (hx : 0 ≤ x) (hxc : x ≤ c) (j₂ : ι)
    (h₂ : ∀ i, i ≠ firstIndex S x hx →
      (loadedPort S x hx).mass j₂ ≤ (loadedPort S x hx).mass i)
    (j : ι) (hj : j ≠ firstIndex S c (hx.trans hxc)) :
    (loadedPort S x hx).mass j₂ ≤ (loadedPort S c (hx.trans hxc)).mass j := by
  let hc := hx.trans hxc
  let first := firstIndex S c hc
  let e := eigenVec S x hx (firstIndex S x hx)
  let u := eigenVec S c hc first
  let v := eigenVec S c hc j
  let z := (loadedPort S x hx).mass j₂
  by_contra! h
  have hv : (loadedPort S c hc).mass j < z := h
  have hu : (loadedPort S c hc).mass first < z := (firstIndex_min S c hc j).trans_lt hv
  obtain ⟨a,b,hab,hPerp⟩ : ∃ a b : ℝ, 0 < a^2+b^2 ∧ e ⬝ᵥ (a • u+b • v)=0 := by
    by_cases he : e ⬝ᵥ u = 0
    · refine ⟨1,0,by norm_num,?_⟩
      simpa using he
    · refine ⟨e ⬝ᵥ v,-(e ⬝ᵥ u),?_,?_⟩
      · have hpos := sq_pos_of_ne_zero (neg_ne_zero.mpr he)
        nlinarith [sq_nonneg (e ⬝ᵥ v)]
      · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
        ring
  let y := a • u+b • v
  have hix : frameCoord S x hx y (firstIndex S x hx) = 0 := by
    rw [frameCoord_apply]
    exact hPerp
  have hSpec := spectral_lower_for_vector S x hx y z (fun i => by
    by_cases hi : i = firstIndex S x hx
    · exact Or.inr (by simpa [hi] using hix)
    · exact Or.inl (h₂ i hi))
  have hM := energy_monotone S x c hxc y
  have hE := energy_two_modes S c hc first j hj.symm a b
  change y ⬝ᵥ y = a^2+b^2 ∧ energy S c y =
       a^2*(loadedPort S c hc).mass first+b^2*(loadedPort S c hc).mass j at hE
  rw [hE.1] at hSpec
  rw [hE.2] at hM
  have hStrict : a^2*(loadedPort S c hc).mass first+b^2*(loadedPort S c hc).mass j <
      z*(a^2+b^2) := by
    have hsum := mul_pos (sub_pos.mpr (max_lt hu hv)) hab
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left
      ((loadedPort S c hc).mass first) ((loadedPort S c hc).mass j)) (sq_nonneg a)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right
      ((loadedPort S c hc).mass first) ((loadedPort S c hc).mass j)) (sq_nonneg b)
    nlinarith
  exact (not_lt_of_ge (hSpec.trans hM)) hStrict

#print axioms lowest_lip_domain
#print axioms loaded_nonfirst_ge_base_second

#print axioms energy_spectral
#print axioms lowest_monotone
#print axioms zero_load_first
#print axioms lowest_in_first_gap

end
end SAQG.Full.Dynamics.LowestLoadedRayleigh
