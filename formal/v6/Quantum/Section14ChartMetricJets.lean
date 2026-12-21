import Quantum.Section14LocalIsometryPremise
import Quantum.Section14DerivativeCovariance

/-! Uniform genuine two-jet bounds of the calibrated metric charts.
The normalized real and compact kinetic metrics use the same
Frobenius constant term, but the exact quadratic commutator
correction has the respective signs +1/3 and -c²/12. The remainder
is bounded uniformly in the base strain by its squared Frobenius
square; no curvature-preserving chart map is assumed. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

theorem section14FrobSq_congr_orthogonal (G X : Section14RealMatrix)
    (hG : Gᵀ*G=1) : section14FrobSq (G*X*Gᵀ)=section14FrobSq X := by
  rw [section14FrobSq_is_trace,section14FrobSq_is_trace]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose]
  have hh : G*(Xᵀ*Gᵀ)*(G*X*Gᵀ)=G*(Xᵀ*X)*Gᵀ := by
    calc
      _ = G*Xᵀ*(Gᵀ*G)*X*Gᵀ := by noncomm_ring
      _ = _ := by rw [hG,mul_one]; noncomm_ring
  rw [hh,Matrix.trace_mul_comm (G*(Xᵀ*X)) Gᵀ,← mul_assoc,hG,one_mul]

theorem section14Comm_congr_orthogonal (G X Y : Section14RealMatrix)
    (hG : Gᵀ*G=1) : section14Comm (G*X*Gᵀ) (G*Y*Gᵀ)=G*section14Comm X Y*Gᵀ := by
  have hMul (A B : Section14RealMatrix) : (G*A*Gᵀ)*(G*B*Gᵀ)=G*(A*B)*Gᵀ := by
    calc
      _ = G*A*(Gᵀ*G)*B*Gᵀ := by noncomm_ring
      _ = _ := by rw [hG,mul_one]; noncomm_ring
  unfold section14Comm
  rw [hMul X Y,hMul Y X]
  simp only [mul_sub,sub_mul]

theorem section14FrobSq_diagonal_real (b : Triplet → ℝ) :
    section14FrobSq (diagonal b)=∑ i, (b i)^2 := by
  rw [section14FrobSq_is_trace,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  simp only [Pi.mul_apply,pow_two]

theorem section14FrobSq_diagonalComm (b : Triplet → ℝ) (T : Section14RealMatrix) :
    section14FrobSq (section14Comm (diagonal b) T) =
       ∑ i, ∑ j, (b i-b j)^2*(T i j)^2 := by
  have hEntry (i j : Triplet) : section14Comm (diagonal b) T i j=(b i-b j)*T i j := by
    simp only [section14Comm,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    ring
  simp only [section14FrobSq,hEntry,mul_pow]

private theorem section14FrameQuadraticReadings (B H G : Section14RealMatrix) (b : Triplet → ℝ)
    (hG₁ : Gᵀ*G=1) (hG₂ : G*Gᵀ=1) (hB : B=G*diagonal b*Gᵀ) :
    let T := Gᵀ*H*G
    section14FrobSq T=section14FrobSq H ∧
    section14FrobSq (section14Comm (diagonal b) T)=section14FrobSq (section14Comm B H) ∧
    ∀ i j, |b i-b j|^2 ≤ 4*section14FrobSq B := by
  let T := Gᵀ*H*G
  have hHT : H=G*T*Gᵀ := by
    unfold T
    calc
      H = (G*Gᵀ)*H*(G*Gᵀ) := by rw [hG₂,one_mul,mul_one]
      _ = _ := by noncomm_ring
  have hDiag : section14FrobSq B=∑ i, (b i)^2 := by
    rw [hB,section14FrobSq_congr_orthogonal G _ hG₁,section14FrobSq_diagonal_real]
  refine ⟨?_,?_,fun i j => ?_⟩
  · exact (section14FrobSq_congr_orthogonal G T hG₁).symm.trans (congrArg section14FrobSq hHT.symm)
  · have hE : section14Comm B H=G*section14Comm (diagonal b) T*Gᵀ := by
      rw [hB,hHT]
      exact section14Comm_congr_orthogonal G _ _ hG₁
    rw [hE,section14FrobSq_congr_orthogonal G _ hG₁]
  · have hi : (b i)^2 ≤ ∑ k : Triplet, (b k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (b k)) (Finset.mem_univ i)
    have hj : (b j)^2 ≤ ∑ k : Triplet, (b k)^2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (b k)) (Finset.mem_univ j)
    rw [hDiag,sq_abs]
    nlinarith only [hi,hj,sq_nonneg (b i+b j)]

private theorem section14Ordered_weightedError (f g w : Triplet → Triplet → ℝ) (M : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i j, |f i j-g i j| ≤ M) :
    |(∑ i, ∑ j, f i j*w i j)-(∑ i, ∑ j, g i j*w i j)| ≤ M*(∑ i, ∑ j, w i j) := by
  have hDiff : (∑ i, ∑ j, f i j*w i j)-(∑ i, ∑ j, g i j*w i j) =
      ∑ i, ∑ j, (f i j-g i j)*w i j := by simp only [sub_mul,Finset.sum_sub_distrib]
  rw [hDiff]
  calc
    _ ≤ ∑ i, |∑ j, (f i j-g i j)*w i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(f i j-g i j)*w i j| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, M*w i j := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul,abs_of_nonneg (hw i j)]
      exact mul_le_mul_of_nonneg_right (h i j) (hw i j)
    _ = _ := by simp only [Finset.mul_sum]

private theorem section14Ordered_quadraticWeight (b : Triplet → ℝ) (T : Section14RealMatrix)
    (k : ℝ) :
    (∑ i, ∑ j, (1+k*(b i-b j)^2)*(T i j)^2) =
      section14FrobSq T+k*section14FrobSq (section14Comm (diagonal b) T) := by
  rw [section14FrobSq_diagonalComm]
  simp only [section14FrobSq,add_mul,one_mul,Finset.sum_add_distrib,
    mul_assoc,Finset.mul_sum]

theorem section14MetricReading_uniform_twoJet (B H : Section14RealMatrix)
    (hB : Bᵀ=B) (hH : Hᵀ=H) (hSmall : 4*section14FrobSq B≤1) :
    |section14HomogeneousMetricReading B H-
      (section14FrobSq H+(1/3)*section14FrobSq (section14Comm B H))| ≤
        (4*section14FrobSq B)^2*section14FrobSq H := by
  obtain ⟨G,b,hG₁,hG₂,hBd,hRead⟩ := section14EveryMetricReading_hasExactOrderedFrame B H hB hH
  let T := Gᵀ*H*G
  obtain ⟨hT,hComm,hGap⟩ := section14FrameQuadraticReadings B H G b hG₁ hG₂ hBd
  let f (i j : Triplet) := (if b i=b j then 1 else Real.sinh (b i-b j)/(b i-b j))^2
  let g (i j : Triplet) := 1+(1/3)*(b i-b j)^2
  let w (i j : Triplet) := (T i j)^2
  have hLocal (i j : Triplet) : |f i j-g i j| ≤ (4*section14FrobSq B)^2 := by
    let δ := b i-b j
    have hδ₂ : |δ|^2≤4*section14FrobSq B := hGap i j
    have hδ : |δ|≤1 := by
      have h : |δ|^2≤(1:ℝ)^2 := by simpa only [one_pow] using hδ₂.trans hSmall
      have hh := sq_le_sq.mp h
      simpa only [abs_abs,abs_one] using hh
    have hf : f i j=(section14Sinhc δ)^2 := by
      by_cases he : b i=b j
      · simp [f,section14Sinhc,δ,he]
      · have hne : δ≠0 := sub_ne_zero.mpr he
        simp only [f,if_neg he,section14Sinhc,if_neg hne,δ]
    have hg : g i j=1+δ^2/3 := by unfold g δ; ring
    rw [hf,hg]
    refine (section14Sinhc_sq_fourthBound δ hδ).trans ?_
    calc
      _ = (|δ|^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hδ₂ 2
  have h := section14Ordered_weightedError f g w ((4*section14FrobSq B)^2)
    (fun i j => sq_nonneg (T i j)) hLocal
  change |(∑ i, ∑ j, f i j*w i j)-(∑ i, ∑ j, g i j*w i j)| ≤
    (4*section14FrobSq B)^2*section14FrobSq T at h
  have hg := section14Ordered_quadraticWeight b T (1/3)
  change (∑ i, ∑ j, g i j*w i j)=_ at hg
  have hRead' : section14HomogeneousMetricReading B H=∑ i, ∑ j, f i j*w i j := hRead
  rw [hRead']
  rw [hg,hT,hComm] at h
  exact h

theorem section14CompactReading_uniform_twoJet (c : ℝ) (hc : c ≠ 0)
    (B H : Section14RealMatrix) (hB : Bᵀ=B) (hSmall : c^2*section14FrobSq B≤1) :
    |section14HomogeneousCompactReading c B H-
      (section14FrobSq H+(-c^2/12)*section14FrobSq (section14Comm B H))| ≤
        (c^2*section14FrobSq B)^2*section14FrobSq H := by
  obtain ⟨G,b,hG₁,hG₂,hBd,hRead⟩ := section14EveryCompactReading_hasExactOrderedFrame c hc B H hB
  let T := Gᵀ*H*G
  obtain ⟨hT,hComm,hGap⟩ := section14FrameQuadraticReadings B H G b hG₁ hG₂ hBd
  let f (i j : Triplet) := (Real.sinc (c*(b i-b j)/2))^2
  let g (i j : Triplet) := 1+(-c^2/12)*(b i-b j)^2
  let w (i j : Triplet) := (T i j)^2
  have hLocal (i j : Triplet) : |f i j-g i j| ≤ (c^2*section14FrobSq B)^2 := by
    let δ := b i-b j
    let z := c*δ/2
    have hδ₂ : δ^2 ≤ 4*section14FrobSq B := by simpa only [sq_abs] using hGap i j
    have hz₂ : |z|^2≤c^2*section14FrobSq B := by
      rw [sq_abs]
      calc
        z^2 = (c^2/4)*δ^2 := by unfold z; ring
        _ ≤ (c^2/4)*(4*section14FrobSq B) := mul_le_mul_of_nonneg_left hδ₂ (by positivity)
        _ = _ := by ring
    have hz : |z|≤1 := by
      have h : |z|^2≤(1:ℝ)^2 := by simpa only [one_pow] using hz₂.trans hSmall
      have hh := sq_le_sq.mp h
      simpa only [abs_abs,abs_one] using hh
    have hg : g i j=1-z^2/3 := by unfold g z δ; ring
    rw [hg]
    change |(Real.sinc z)^2-(1-z^2/3)| ≤ _
    refine (section14Sinc_sq_fourthBound z hz).trans ?_
    calc
      _ = (|z|^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hz₂ 2
  have h := section14Ordered_weightedError f g w ((c^2*section14FrobSq B)^2)
    (fun i j => sq_nonneg (T i j)) hLocal
  change |(∑ i, ∑ j, f i j*w i j)-(∑ i, ∑ j, g i j*w i j)| ≤
    (c^2*section14FrobSq B)^2*section14FrobSq T at h
  have hg := section14Ordered_quadraticWeight b T (-c^2/12)
  change (∑ i, ∑ j, g i j*w i j)=_ at hg
  have hRead' : section14HomogeneousCompactReading c B H=∑ i, ∑ j, f i j*w i j := hRead
  rw [hRead']
  rw [hg,hT,hComm] at h
  exact h

theorem section14SpatialChartMetric_eq_actual_reading (p H : Section14ChartCoord) :
    section14SpatialChartMetric p H H = section14HomogeneousMetricReading
      (section14SymmTraceFreeMatrix p) (section14SymmTraceFreeMatrix H) := by
  unfold section14SpatialChartMetric section14SpatialChartPoint section14SpatialChartRate
    section14HomogeneousMetricReading section14SPDMetric
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  ring

theorem section14CompactChartMetric_eq_actual_reading (c : ℝ) (p H : Section14ChartCoord) :
    section14CompactChartMetric c p H H = section14HomogeneousCompactReading c
      (section14SymmTraceFreeMatrix p) (section14SymmTraceFreeMatrix H) := by
  unfold section14CompactChartMetric section14HomogeneousCompactReading section14CompactChartRate
  rw [div_eq_mul_inv,mul_comm]

#print axioms section14FrobSq_congr_orthogonal
#print axioms section14FrobSq_diagonalComm
#print axioms section14MetricReading_uniform_twoJet
#print axioms section14CompactReading_uniform_twoJet
#print axioms section14SpatialChartMetric_eq_actual_reading
#print axioms section14CompactChartMetric_eq_actual_reading
end SAQG.Quantum
