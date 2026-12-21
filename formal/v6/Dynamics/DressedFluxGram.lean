import Dynamics.DressedFluxProjection
import Dynamics.LoadedPair

/-! §18 zero-load reciprocal comparison on the actual visible finite support. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum
variable {ι : Type*} [Fintype ι]

def reciprocalFluxWeight (S : SpectralPort ι) (j : ι) : ℝ :=
  2*(∑ i, ((fluxProjection (S.mass i) (S.mass j)
             (Real.sqrt (S.p i)*Real.sqrt (S.p j)) 0).1^2 +
          (fluxProjection (S.mass i) (S.mass j)
             (Real.sqrt (S.p i)*Real.sqrt (S.p j)) 0).2^2))

theorem reciprocalFluxWeight_exact (S : SpectralPort ι) (j : ι) :
    reciprocalFluxWeight S j =
      2*S.p j*(∑ i, S.p i*(S.mass j/(S.mass i+S.mass j))) := by
  unfold reciprocalFluxWeight
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(fluxProjection_incident_work _ _ _ (S.positive i) (S.positive j)).2,
    mul_pow,Real.sq_sqrt (S.p_nonneg i),Real.sq_sqrt (S.p_nonneg j)]
  ring

theorem reciprocalFluxWeight_total (S : SpectralPort ι) :
    (∑ j, reciprocalFluxWeight S j) = 1 := by
  classical
  let A (j i : ι) := S.p j*S.p i*(S.mass j/(S.mass i+S.mass j))
  have hA (j i : ι) : A j i+A i j=S.p j*S.p i := by
    unfold A
    rw [add_comm (S.mass j) (S.mass i)]
    have h : S.mass i+S.mass j ≠ 0 := (add_pos (S.positive i) (S.positive j)).ne'
    field_simp [h]
    <;> ring
  have hs : (∑ j, reciprocalFluxWeight S j) = 2*(∑ j,∑ i, A j i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [reciprocalFluxWeight_exact, Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A
    ring
  rw [hs,two_mul,
    show (∑ j,∑ i, A j i) + (∑ j,∑ i, A j i) =
        (∑ j,∑ i, (A j i+A i j)) by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun i j => A j i)]]
  simp_rw [hA,← Finset.mul_sum,S.p_unit,mul_one]
  exact S.p_unit

#print axioms reciprocalFluxWeight_exact
#print axioms reciprocalFluxWeight_total
end SAQG.Full.Dynamics
