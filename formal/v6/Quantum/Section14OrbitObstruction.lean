import Quantum.Section14SPDCurvatureTransport
import Quantum.Section14CompactCurvatureTransport
import Quantum.Section14ExponentialOrbits

/-! With explicit calibrated affine and unitary congruence charts,
no tangent identification can preserve the actual contracted
curvatures at any represented point. Arbitrary-map naturality on
a separately bundled manifold is not used as an unproved axiom. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
open scoped Matrix Matrix.Norms.Operator SAQG.Quantum.Section14MatrixNorm
open Matrix NormedSpace
namespace SAQG.Quantum

/-- The measurable contractions to be matched in any chosen orbit frames. -/
def Section14OrbitMatch (R : Section14RealMatrix) (G : Matrix Triplet Triplet ℂ)
    (Φ : Section14RealMatrix → Section14RealMatrix) : Prop :=
  ∀ X Y : Section14RealMatrix, Xᵀ=X → Yᵀ=Y → X.trace=0 → Y.trace=0 →
    section14SPDMetric (section14RealCongr R 1) (section14SPDOrbitCurvature R X Y Y)
      (section14RealCongr R X) = section14CompactOrbitGauss G (Φ X) (Φ Y)

theorem section14OrbitCurvature_noMatching (R : Section14RealMatrix) (G : Matrix Triplet Triplet ℂ)
    (hR : IsUnit R.det) (hG : Gᴴ*G=1) (Φ : Section14RealMatrix → Section14RealMatrix)
    (hΦ : ∀ X, Xᵀ=X → (Φ X)ᵀ=Φ X) : ¬ Section14OrbitMatch R G Φ := by
  intro hMatch
  obtain ⟨X,Y,hX,hY,hXt,hYt,hC⟩ := section14_noncommutingWitness
  have hh := hMatch X Y hX hY hXt hYt
  rw [section14SPDOrbitCurvature_actual_contraction R X Y hR hX hY,
    section14CompactOrbitGauss_actual G (Φ X) (Φ Y) hG (hΦ X hX) (hΦ Y hY)] at hh
  have hF := section14FrobSq_pos _ hC
  have hP := section14FrobSq_nonneg (section14Comm (Φ X) (Φ Y))
  linarith only [hh,hF,hP]

theorem section14ActualSector_noCurvatureMatching (Q B : Section14RealMatrix)
    (hQ : Q.PosDef) (hQt : Q.det=1) (hB : Bᵀ=B) (hBt : B.trace=0) :
    ∃ (R : Section14RealMatrix) (G : Matrix Triplet Triplet ℂ),
      R.det=1 ∧ G ∈ Matrix.specialUnitaryGroup Triplet ℂ ∧
      Q=R*Rᵀ ∧ exp (Complex.I • B.map Complex.ofReal)=G*Gᵀ ∧
      ∀ Φ : Section14RealMatrix → Section14RealMatrix,
        (∀ X, Xᵀ=X → (Φ X)ᵀ=Φ X) → ¬ Section14OrbitMatch R G Φ := by
  obtain ⟨R,hR,hQ',_⟩ := section14UnimodularSPD_congruenceRepresentative Q hQ hQt
  obtain ⟨G,hG,hU⟩ := section14CompactExponential_congruenceRepresentative B hB hBt
  refine ⟨R,G,hR,hG,hQ',hU,fun Φ hΦ => ?_⟩
  have hR' : IsUnit R.det := by rw [hR]; exact isUnit_one
  have hG' : Gᴴ*G=1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hG).1
  exact section14OrbitCurvature_noMatching R G hR' hG' Φ hΦ

#print axioms section14OrbitCurvature_noMatching
#print axioms section14ActualSector_noCurvatureMatching
end SAQG.Quantum
