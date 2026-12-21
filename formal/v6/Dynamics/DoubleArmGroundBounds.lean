import Dynamics.DoubleArmCoherent
import Dynamics.DoubleArmGuide

/-! Exact uniform finite-spin preparation estimates from the actual
quiet-guide law and the genuine coherent Schwinger trial vector.
No transition weights, gaps, or restoring constants are refitted. -/
noncomputable section
open MeasureTheory Matrix SAQG.Full.Dynamics
namespace SAQG.Full.Dynamics.DoubleArm

private theorem diagonal_energy (a : Fin (N+1)→ℝ) (v : State N) :
    energy (diagonal a) v=∑ i,a i*(v i)^2 := by
  unfold energy dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

theorem load_energy_split (P : GuideSupport) (N : ℕ) (ν L X a b ħ Ω : ℝ) (v : State N) :
    energy (loadHamiltonian P N ν L X a b ħ Ω) v =
      (∑ i, quietPotential P N ν L X a b i*(v i)^2) +
        (ħ*Ω)*(spinJ N*normSq v-energy (spinOne N) v) := by
  unfold loadHamiltonian
  have hα (d : Fin (N+1)→ℝ) :
      energy (diagonal d-(ħ*Ω) • spinOne N) v =
        energy (diagonal d) v-(ħ*Ω)*energy (spinOne N) v := by
    unfold energy
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rw [hα,diagonal_energy]
  simp_rw [add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold normSq dotProduct
  simp only [pow_two]
  ring

def quadraticUpper (P : GuideSupport) (X a b d : ℝ) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) : ℝ :=
  (X^2/d^3)*(doubleGuideMeasure P a b d hd hg).real Set.univ/(8*Real.pi)

theorem actual_guide_imbalance_energy_envelope (P : GuideSupport) (N : ℕ) (ν L X a b d : ℝ)
    (hN : 0<N) (hν : 0≤ν) (hL : 0≤L) (hX : 0<X) (ha : 0<a) (hb : 0<b) (hd : 0<d)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) (v : State N) :
    let B := quietQuadratic P X a b d hd hg
    let C := quadraticUpper P X a b d hd hg
    0<B ∧ 0≤C ∧
      (ν*spinJ N*L)*B*imbalanceMoment v 2≤∑ i,quietPotential P N ν L X a b i*(v i)^2 ∧
      (∑ i,quietPotential P N ν L X a b i*(v i)^2)≤(ν*spinJ N*L)*C*imbalanceMoment v 2 := by
  intro B C
  have hQ (i : Fin (N+1)) : |imbalance i|≤1 := by
    have h := imbalance_sq_lt_one hN i
    rw [← sq_abs] at h
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (zero_le_one : (0:ℝ)≤1) (by norm_num : (2:ℕ)≠0)
    have hh' : 1 < |imbalance i|^2 := by simpa only [one_pow] using hh
    exact (not_lt_of_ge hh'.le) h
  have H (i : Fin (N+1)) := actual_split_guide_and_reserve P X a b d (imbalance i) hX ha hb hd hg (hQ i)
  have hM : 0≤ν*spinJ N*L := mul_nonneg (mul_nonneg hν (spinJ_pos hN).le) hL
  have hC : 0≤C := by unfold C quadraticUpper; positivity
  have hc (i : Fin (N+1)) :
      B*(imbalance i)^2 ≤ splitWork P X a b (imbalance i)-guideWorkJ P X a b ∧
      splitWork P X a b (imbalance i)-guideWorkJ P X a b≤C*(imbalance i)^2 := by
    refine ⟨(H i).2.1,?_⟩
    have HH := (H i).2.2.1
    unfold C quadraticUpper
    convert HH using 1
    ring
  refine ⟨(H 0).1,hC,?_,?_⟩
  · unfold imbalanceMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold quietPotential
    have Hi := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc i).1 hM) (sq_nonneg (v i))
    convert Hi using 1
    ring
  · unfold imbalanceMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold quietPotential
    have Hi := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc i).2 hM) (sq_nonneg (v i))
    convert Hi using 1
    ring

/-- A parameter- and N-explicit bound in place of an asymptotic
assumption. Control and coherence refer to the same one stationary
state of the real H_load. -/
theorem actual_stationary_spin_ground_uniform (P : GuideSupport) (N : ℕ)
    (ν L X a b d ħ Ω : ℝ)
    (hN : 0<N) (hν : 0<ν) (hL : 0<L) (hX : 0<X) (ha : 0<a) (hb : 0<b)
    (hd : 0<d) (hħ : 0<ħ) (hΩ : 0<Ω)
    (hg : ∀ k ∈ P.levels, d≤k.mass^2) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    let B := quietQuadratic P X a b d hd hg
    let C := quadraticUpper P X a b d hd hg
    ∃ E : ℝ, ∃ ψ : State N, normSq ψ=1 ∧ H *ᵥ ψ=E • ψ ∧
      imbalanceMoment ψ 1=0 ∧ 0 < imbalanceMoment ψ 2 ∧
      0≤E ∧ E≤ν*L*C/2 ∧
      imbalanceMoment ψ 2≤C/(2*B*spinJ N) ∧
      (spinJ N-energy (spinOne N) ψ)≤ν*L*C/(2*ħ*Ω) := by
  intro H B C
  obtain ⟨E,ψ,hψ,hψPos,hEig,_,hMean,hMin,_⟩ := physical_ground_reflection_and_zero_mean
    P N ν L X a b ħ Ω hħ hΩ
  have hZero : imbalanceMoment ψ 1=0 := by simpa [imbalanceMoment,magneticMean] using hMean
  have hPosM : 0 < imbalanceMoment ψ 2 := by
    simpa [magneticCenteredMoment,imbalanceMoment] using positive_centered_imbalance N hN ψ hψPos 0
  have hEnv (v : State N) := actual_guide_imbalance_energy_envelope
    P N ν L X a b d hN hν.le hL.le hX ha hb hd hg v
  have hB : 0<B := (hEnv ψ).1
  have hC : 0≤C := (hEnv ψ).2.1
  have hj := spinJ_pos hN
  have hCoeff : 0<ν*spinJ N*L*B := by positivity
  have hΩħ : 0<ħ*Ω := by positivity
  have hSpin : 0≤spinJ N-energy (spinOne N) ψ := by
    have HH := spinOne_energy_le N ψ
    rw [hψ,mul_one] at HH
    linarith
  have hψE : energy H ψ=E := by
    unfold energy
    rw [hEig,dotProduct_smul,smul_eq_mul,show ψ ⬝ᵥ ψ=1 from hψ,mul_one]
  have hE₁ : ν*spinJ N*L*B*imbalanceMoment ψ 2+
      (ħ*Ω)*(spinJ N-energy (spinOne N) ψ)≤E := by
    rw [← hψE,load_energy_split,hψ,mul_one]
    exact add_le_add (hEnv ψ).2.2.1 le_rfl
  have hE₀ : 0≤E := le_trans
    (add_nonneg (mul_nonneg hCoeff.le hPosM.le) (mul_nonneg hΩħ.le hSpin)) hE₁
  let t := coherentState N
  have ht : normSq t=1 := coherentState_norm N
  have htEig : energy (spinOne N) t=spinJ N := by
    unfold energy
    rw [coherentState_spinOne,dotProduct_smul,smul_eq_mul,show t ⬝ᵥ t=1 from ht,mul_one]
  have htrial : E≤ν*spinJ N*L*C*(1/(2*(spinJ N+1))) := by
    have he := hMin t
    rw [ht,mul_one,load_energy_split,ht,htEig,mul_one,sub_self,mul_zero,add_zero] at he
    have hU := (hEnv t).2.2.2
    have h₂ : imbalanceMoment t 2=1/(2*(spinJ N+1)) := (coherentState_imbalance_two_four N hN).1
    rw [h₂] at hU
    exact he.trans hU
  have hE₂ : E≤ν*L*C/2 := by
    refine htrial.trans ?_
    have hr : spinJ N/(spinJ N+1)≤1 := (div_le_one (by positivity)).2 (by linarith)
    have he : ν*spinJ N*L*C*(1/(2*(spinJ N+1))) =
        (ν*L*C/2)*(spinJ N/(spinJ N+1)) := by
      field_simp [show spinJ N+1≠0 by positivity] <;> ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hr
  have hBound₁ : imbalanceMoment ψ 2≤C/(2*B*spinJ N) := by
    have h : ν*spinJ N*L*B*imbalanceMoment ψ 2≤ν*L*C/2 :=
      (le_add_of_nonneg_right (mul_nonneg hΩħ.le hSpin)).trans (hE₁.trans hE₂)
    apply (le_div_iff₀ (show 0<2*B*spinJ N by positivity)).2
    apply le_of_mul_le_mul_left ?_ (show 0<ν*L/2 by positivity)
    nlinarith only [h]
  have hBound₂ : spinJ N-energy (spinOne N) ψ≤ν*L*C/(2*ħ*Ω) := by
    have h : (ħ*Ω)*(spinJ N-energy (spinOne N) ψ)≤ν*L*C/2 :=
      (le_add_of_nonneg_left (mul_nonneg hCoeff.le hPosM.le)).trans (hE₁.trans hE₂)
    apply (le_div_iff₀ (show 0<2*ħ*Ω by positivity)).2
    linarith
  exact ⟨E,ψ,hψ,hEig,hZero,hPosM,hE₀,hE₂,hBound₁,hBound₂⟩

#print axioms actual_guide_imbalance_energy_envelope
#print axioms actual_stationary_spin_ground_uniform
end SAQG.Full.Dynamics.DoubleArm
