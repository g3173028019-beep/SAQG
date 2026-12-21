import Dynamics.DoubleArmFiniteSqueezeGram
import Dynamics.DoubleArmOscillator
import Dynamics.DoubleArmGroundBounds

/-! The original full finite guide dominates the physical squeezed
quadratic level minus an explicit O(1/j) finite Casimir correction.
The proof completes the exact finite square on the original Hilbert
space; no conjectured oscillator domain or finite eigenvalue is used. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1600000

private theorem original_shift_normSq (x : ℝ) (A : RealLoad N) (v : State N) :
    normSq (x • v-A *ᵥ v) = x^2*normSq v-2*x*energy A v+normSq (A *ᵥ v) := by
  unfold normSq energy
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm (A *ᵥ v) v]
  ring

private theorem original_transverse_square (N : ℕ) (hN : 0 < N) (v : State N) :
    (spinJ N*(spinJ N+1))*imbalanceMoment v 2 = normSq (spinThree N *ᵥ v) := by
  let j := spinJ N
  have hj : 0 < j := spinJ_pos hN
  have hr : 0 < spinRadius N := by
    change 0 < Real.sqrt (j*(j+1))
    positivity
  have hsq : (spinRadius N)^2=j*(j+1) := by
    change (Real.sqrt (j*(j+1)))^2=j*(j+1)
    exact Real.sq_sqrt (by positivity)
  unfold imbalanceMoment normSq dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (spinThree N *ᵥ v) i=magneticLabel i*v i from Matrix.mulVec_diagonal _ _ _]
  unfold imbalance
  rw [div_pow,← hsq]
  field_simp [hr.ne']
  <;> ring

theorem actual_moving_guide_spin_squeeze_lower
    (P : GuideSupport) (N : ℕ) (ν L X a b d ħ Ω : ℝ) (v : State N)
    (hN : 0 < N) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0<ħ) (hΩ : 0<Ω) (hg : ∀ k ∈ P.levels,d ≤ k.mass^2) :
    let j := spinJ N
    let τ := ħ*Ω
    let Bj := (ν*L*quietQuadratic P X a b d hd hg)*(j/(j+1))
    let Δ := oscillatorGap τ Bj
    (oscillatorExcess τ Bj-Δ^2/(8*τ*j))*normSq v+
      (Δ/(2*j))*normSq (physicalMagneticSqueeze N (oscillatorSqueeze τ Bj) *ᵥ v) ≤ 
      energy (loadHamiltonian P N ν L X a b ħ Ω) v := by
  intro j τ Bj Δ
  have hj : 0 < j := spinJ_pos hN
  have hj' : 0 < j+1 := by positivity
  have hτ : 0 < τ := mul_pos hħ hΩ
  let B := quietQuadratic P X a b d hd hg
  have E := actual_guide_imbalance_energy_envelope P N ν L X a b d hN hν hL hX ha hb hd hg v
  have hB : 0 < B := E.1
  have hBj : 0 ≤ Bj := by change 0 ≤ (ν*L*B)*(j/(j+1)); positivity
  have hS := oscillator_squeeze_identity τ Bj hτ hBj
  let s := oscillatorSqueeze τ Bj
  obtain ⟨hΔ,hs,hQ,hP⟩ := hS
  let Z := normSq (spinThree N *ᵥ v)
  let K := normSq (skewMagneticSpin N *ᵥ v)
  let A₂ := normSq (spinOne N *ᵥ v)
  let A := energy (spinOne N) v
  let n := normSq v
  let U := normSq (physicalMagneticSqueeze N s *ᵥ v)
  let S := normSq ((j-Δ/(2*τ)) • v-spinOne N *ᵥ v)
  have hZ : j*(j+1)*imbalanceMoment v 2=Z := original_transverse_square N hN v
  have hG : Bj/j*Z+τ*(j*n-A) ≤ energy (loadHamiltonian P N ν L X a b ħ Ω) v := by
    rw [load_energy_split]
    have e : Bj/j*Z = (ν*j*L)*B*imbalanceMoment v 2 := by
      rw [← hZ]
      change ((ν*L*B)*(j/(j+1)))/j*(j*(j+1)*imbalanceMoment v 2)=_
      field_simp [hj.ne',hj'.ne']
      <;> ring
    rw [e]
    exact add_le_add E.2.2.1 (le_refl _)
  have hC : A₂+Z+K=j*(j+1)*n := actual_magnetic_three_norms_eq N v
  have hK : K=j*(j+1)*n-A₂-Z := by linarith only [hC]
  have hU : U=s^2*Z+(s⁻¹)^2*K-A := actual_magnetic_squeezed_norm_eq N s hs.ne' v
  have hScaled : Δ*U=(τ+2*Bj)*Z+τ*K-Δ*A := by
    rw [hU]
    change Δ*s^2=τ+2*Bj at hQ
    change Δ*(s⁻¹)^2=τ at hP
    linear_combination Z*hQ+K*hP
  have hS' : S=(j-Δ/(2*τ))^2*n-2*(j-Δ/(2*τ))*A+A₂ :=
    original_shift_normSq (j-Δ/(2*τ)) (spinOne N) v
  have hEq : Bj/j*Z+τ*(j*n-A) =
      (oscillatorExcess τ Bj-Δ^2/(8*τ*j))*n + (Δ/(2*j))*U + (τ/(2*j))*S := by
    have hu : (Δ/(2*j))*U = ((τ+2*Bj)*Z+τ*K-Δ*A)/(2*j) := by
      rw [← hScaled]
      ring
    rw [hu,hS',hK]
    change _ = ((Δ-τ)/2-Δ^2/(8*τ*j))*n+
       ((τ+2*Bj)*Z+τ*(j*(j+1)*n-A₂-Z)-Δ*A)/(2*j)+
       τ/(2*j)*((j-Δ/(2*τ))^2*n-2*(j-Δ/(2*τ))*A+A₂)
    field_simp [hj.ne',hτ.ne']
    <;> ring
  have hS₀ : 0 ≤ S := normSq_nonneg _
  change (oscillatorExcess τ Bj-Δ^2/(8*τ*j))*n + (Δ/(2*j))*U ≤ _
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ τ/(2*j)) hS₀)).trans (hEq.symm.trans_le hG)

#print axioms actual_moving_guide_spin_squeeze_lower
end SAQG.Full.Dynamics.DoubleArm
