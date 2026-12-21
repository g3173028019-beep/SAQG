import Quantum.Section14OrderedKinetic
import Quantum.Section14InvariantMetrics

/-! The actual homogeneous matrix exponential differential follows
the orthogonal change to the diagonal frame. This bridges the
calculated ordered multipliers to arbitrarily oriented real strains. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

variable {K : Type} [RCLike K]

theorem section14ExpFD_actualLine (D H : Section14Mat K) :
    HasDerivAt (fun t : K => exp (D+t • H)) (section14ExpFD D H) 0 := by
  have hL : HasDerivAt (fun t : K => D+t • H) H 0 := by
    have h := ((hasDerivAt_id (0:K)).smul_const H).const_add D
    rw [one_smul] at h
    exact h
  exact (section14ExpFD_valid (K:=K) D).comp_hasDerivAt_of_eq 0 hL (by simp)

theorem section14ExpFD_conjugation (G D H : Section14Mat K) (hG : IsUnit G) :
    section14ExpFD (G*D*G⁻¹) (G*H*G⁻¹) = G*section14ExpFD D H*G⁻¹ := by
  have hL : (fun t : K => exp (G*D*G⁻¹+t • (G*H*G⁻¹))) =
      (fun t : K => G*exp (D+t • H)*G⁻¹) := by
    funext t
    have hh : G*D*G⁻¹+t • (G*H*G⁻¹)=G*(D+t • H)*G⁻¹ := by
      simp only [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [hh]
    exact Matrix.exp_conj G (D+t • H) hG
  have h := ((section14ExpFD_actualLine D H).const_mul G).mul_const G⁻¹
  rw [← hL] at h
  exact (section14ExpFD_actualLine (G*D*G⁻¹) (G*H*G⁻¹)).unique h

noncomputable def section14HomogeneousMetricReading (B H : Section14Mat ℝ) : ℝ :=
  let q := exp ((2:ℝ) • B)
  let W := (1/2:ℝ) • section14ExpFD ((2:ℝ) • B) ((2:ℝ) • H)
  section14SPDMetric q W W

theorem section14HomogeneousMetricReading_frame (B H G : Section14Mat ℝ)
    (hg : G*Gᵀ=1) :
    section14HomogeneousMetricReading (G*B*Gᵀ) (G*H*Gᵀ) =
      section14HomogeneousMetricReading B H := by
  have hInv : G⁻¹=Gᵀ := Matrix.inv_eq_right_inv hg
  have hdet : IsUnit G.det := by
    have hh : G.det * Gᵀ.det=1 := by rw [← Matrix.det_mul,hg,Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hh
  have hU : IsUnit G := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hScale (X : Section14Mat ℝ) : (2:ℝ) • (G*X*Gᵀ)=G*((2:ℝ) • X)*Gᵀ := by
    simp only [Matrix.mul_smul,Matrix.smul_mul]
  unfold section14HomogeneousMetricReading
  dsimp only
  simp only [hScale]
  have hExp : exp (G*((2:ℝ) • B)*Gᵀ)=G*exp ((2:ℝ) • B)*Gᵀ := by
    rw [← hInv]
    exact Matrix.exp_conj G _ hU
  have hDeriv : section14ExpFD (G*((2:ℝ) • B)*Gᵀ) (G*((2:ℝ) • H)*Gᵀ) =
      G*section14ExpFD ((2:ℝ) • B) ((2:ℝ) • H)*Gᵀ := by
    rw [← hInv]
    exact section14ExpFD_conjugation G _ _ hU
  rw [hExp,hDeriv]
  have hHalf (X : Section14Mat ℝ) : (1/2:ℝ) • (G*X*Gᵀ)=G*((1/2:ℝ) • X)*Gᵀ := by
    simp only [Matrix.mul_smul,Matrix.smul_mul]
  simp only [hHalf]
  exact section14SPDMetric_congruence G _ _ _ hdet

theorem section14EveryMetricReading_hasExactOrderedFrame (B H : Section14Mat ℝ)
    (hB : Bᵀ=B) (hH : Hᵀ=H) :
    ∃ G : Section14Mat ℝ, ∃ b : Triplet → ℝ,
      Gᵀ*G=1 ∧ G*Gᵀ=1 ∧ B=G*diagonal b*Gᵀ ∧
        section14HomogeneousMetricReading B H =
          ∑ i, ∑ j, (if b i=b j then 1 else Real.sinh (b i-b j)/(b i-b j))^2*((Gᵀ*H*G) i j)^2 := by
  obtain ⟨G,b,hG₁,hG₂,hbe⟩ := section14RealDiagonalization B hB
  let T := Gᵀ*H*G
  have hT : Tᵀ=T := by simp only [T,Matrix.transpose_mul,Matrix.transpose_transpose,hH,Matrix.mul_assoc]
  have hHT : H=G*T*Gᵀ := by
    unfold T
    calc
      H = (G*Gᵀ)*H*(G*Gᵀ) := by rw [hG₂,one_mul,mul_one]
      _ = _ := by noncomm_ring
  refine ⟨G,b,hG₁,hG₂,hbe,?_⟩
  have hCov : section14HomogeneousMetricReading B H=section14HomogeneousMetricReading (diagonal b) T := by
    rw [hbe,hHT]
    exact section14HomogeneousMetricReading_frame _ _ _ hG₂
  rw [hCov]
  have hMatrix : (2:ℝ) • (diagonal b) = diagonal (fun i => 2*b i) := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [Matrix.diagonal_apply_eq,smul_eq_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  unfold section14HomogeneousMetricReading
  dsimp only
  rw [hMatrix]
  exact section14MetricTrace_ordered b T hT

noncomputable def section14HomogeneousCompactReading (c : ℝ) (B H : Section14Mat ℝ) : ℝ :=
  let D := (Complex.I*(c:ℂ)) • B.map Complex.ofReal
  let V := section14ExpFD D ((Complex.I*(c:ℂ)) • H.map Complex.ofReal)
  (Vᴴ*V).trace.re/c^2

theorem section14HomogeneousCompactReading_frame (c : ℝ) (B H G : Section14Mat ℝ)
    (hg : G*Gᵀ=1) (hg' : Gᵀ*G=1) :
    section14HomogeneousCompactReading c (G*B*Gᵀ) (G*H*Gᵀ) =
      section14HomogeneousCompactReading c B H := by
  let C := G.map Complex.ofReal
  let K := Gᵀ.map Complex.ofReal
  have hMap (X Y : Section14Mat ℝ) : (X*Y).map Complex.ofReal=X.map Complex.ofReal*Y.map Complex.ofReal := by
    ext i j
    exact RingHom.map_matrix_mul X Y i j Complex.ofRealHom
  have hOne : (1:Section14Mat ℝ).map Complex.ofReal=1 := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  have hCt : Cᵀ=K := rfl
  have hCs : Cᴴ=K := by
    ext i j
    simp only [C,K,Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.map_apply,
      Complex.star_def,Complex.conj_ofReal]
  have hCK : C*K=1 := by change G.map Complex.ofReal*Gᵀ.map Complex.ofReal=1; rw [←hMap,hg,hOne]
  have hKC : K*C=1 := by change Gᵀ.map Complex.ofReal*G.map Complex.ofReal=1; rw [←hMap,hg',hOne]
  have hInv : C⁻¹=K := Matrix.inv_eq_right_inv hCK
  have hU : IsUnit C := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    IsUnit.of_mul_eq_one K.det (by rw [← Matrix.det_mul,hCK,Matrix.det_one])
  let z : ℂ := Complex.I*(c:ℂ)
  have hConj (X : Section14Mat ℝ) :
      z • (G*X*Gᵀ).map Complex.ofReal = C*(z • X.map Complex.ofReal)*C⁻¹ := by
    rw [hInv,hMap,hMap]
    simp only [C,K,Matrix.mul_smul,Matrix.smul_mul]
  let D := z • B.map Complex.ofReal
  let Z := z • H.map Complex.ofReal
  let V := section14ExpFD D Z
  change ((section14ExpFD (z • (G*B*Gᵀ).map Complex.ofReal) (z • (G*H*Gᵀ).map Complex.ofReal))ᴴ*
    section14ExpFD (z • (G*B*Gᵀ).map Complex.ofReal) (z • (G*H*Gᵀ).map Complex.ofReal)).trace.re/c^2 = _
  rw [hConj B,hConj H,section14ExpFD_conjugation C D Z hU,hInv,← hCt]
  have hm := section14CompactFrobenius_congruence C V V (by rw [hCs,hKC])
  change ((C*V*Cᵀ)ᴴ*(C*V*Cᵀ)).trace.re/c^2 = (Vᴴ*V).trace.re/c^2
  rw [hm]

theorem section14EveryCompactReading_hasExactOrderedFrame (c : ℝ) (hc : c ≠ 0)
    (B H : Section14Mat ℝ) (hB : Bᵀ=B) :
    ∃ G : Section14Mat ℝ, ∃ b : Triplet → ℝ,
      Gᵀ*G=1 ∧ G*Gᵀ=1 ∧ B=G*diagonal b*Gᵀ ∧
      section14HomogeneousCompactReading c B H =
        ∑ i, ∑ j, (Real.sinc (c*(b i-b j)/2))^2*((Gᵀ*H*G) i j)^2 := by
  obtain ⟨G,b,hG₁,hG₂,hbe⟩ := section14RealDiagonalization B hB
  let T := Gᵀ*H*G
  have hHT : H=G*T*Gᵀ := by
    unfold T
    calc
      H = (G*Gᵀ)*H*(G*Gᵀ) := by rw [hG₂,one_mul,mul_one]
      _ = _ := by noncomm_ring
  refine ⟨G,b,hG₁,hG₂,hbe,?_⟩
  have hCov : section14HomogeneousCompactReading c B H=section14HomogeneousCompactReading c (diagonal b) T := by
    rw [hbe,hHT]
    exact section14HomogeneousCompactReading_frame c _ _ _ hG₂ hG₁
  rw [hCov]
  have hDiag : (Complex.I*(c:ℂ)) • (diagonal b).map Complex.ofReal =
      diagonal (fun i => Complex.I*((c*b i:ℝ):ℂ)) := by
    rw [Matrix.diagonal_map Complex.ofReal_zero,← Matrix.diagonal_smul]
    congr 1
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc]
  unfold section14HomogeneousCompactReading
  dsimp only
  rw [hDiag]
  exact section14CompactTrace_ordered c hc b T

#print axioms section14ExpFD_actualLine
#print axioms section14ExpFD_conjugation
#print axioms section14HomogeneousMetricReading_frame
#print axioms section14EveryMetricReading_hasExactOrderedFrame
#print axioms section14HomogeneousCompactReading_frame
#print axioms section14EveryCompactReading_hasExactOrderedFrame
end SAQG.Quantum
