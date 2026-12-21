import Dynamics.DoubleArmPhysicalCreationPrefix
import Dynamics.DoubleArmFiniteFirstGapVariational
import Dynamics.DoubleArmFiniteSqueezeLower

/-! Quantified lower bound on the true first loaded-spin excitation.
Everything here remains finite: the first two original eigenstates,
physical number-tail estimate, exact creation map and dimension one
complement, and the positive same-guide quadratic remainder. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 2000000

theorem actual_finite_guide_first_upper_number_cut_lower
    (P : GuideSupport) (N K : ℕ) (ν L X a b d ħ Ω E₀ E₁ C : ℝ)
    (g f : State N) (hK : K+2 ≤ N)
    (hκ : (K:ℝ) < spinJ N)
    (hν : 0 ≤ ν) (hL : 0 ≤ L) (hX : 0 < X) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hħ : 0 < ħ) (hΩ : 0 < Ω) (hg : ∀ i ∈ P.levels,d ≤ i.mass^2)
    (hNorm₀ : normSq g=1) (hNorm₁ : normSq f=1) (hOrth : g⬝ᵥf=0)
    (hEig₀ : loadHamiltonian P N ν L X a b ħ Ω *ᵥ g=E₀ • g)
    (hEig₁ : loadHamiltonian P N ν L X a b ħ Ω *ᵥ f=E₁ • f)
    (hE : E₀ ≤ E₁) (hCap : E₁ ≤ C)
    (hTail₀ : 0 < 1-C/(ħ*Ω*((K+2:ℕ):ℝ))) :
    let j := spinJ N
    let τ := ħ*Ω
    let Bj := (ν*L*quietQuadratic P X a b d hd hg)*(j/(j+1))
    let Δ := oscillatorGap τ Bj
    oscillatorExcess τ Bj-Δ^2/(8*τ*j)+
      Δ*(1-(K:ℝ)/j)*(1-C/(τ*((K+2:ℕ):ℝ))) ≤ E₁ := by
  intro j τ Bj Δ
  let H := loadHamiltonian P N ν L X a b ħ Ω
  let s := oscillatorSqueeze τ Bj
  let bOp := normalizedPhysicalSqueeze N s
  let embed := physicalPrefixEmbed N (K+2)
  let read := physicalPrefixRead N (K+2) (by omega)
  let prep := physicalPrefixEmbed N (K+1)
  let create := physicalTruncatedCreation N K hK s
  have hN : 0 < N := by omega
  have hj : 0 < j := spinJ_pos hN
  have hτ : 0<τ := mul_pos hħ hΩ
  have hBright : 0 < quietQuadratic P X a b d hd hg :=
    (actual_guide_imbalance_energy_envelope P N ν L X a b d hN hν hL hX ha hb hd hg g).1
  have hBj : 0 ≤ Bj := by unfold Bj; positivity
  have Hs := oscillator_squeeze_identity τ Bj hτ hBj
  have hs : 0 < s := Hs.2.1
  have hΔ : 0 ≤ Δ := Real.sqrt_nonneg _
  have hℓ : 0 ≤ 1-(K:ℝ)/j := (sub_pos.2 ((div_lt_one hj).2 hκ)).le
  refine finite_first_level_lower_of_prefix_creation H bOp E₀ E₁
    (oscillatorExcess τ Bj-Δ^2/(8*τ*j)) Δ (1-(K:ℝ)/j)
    (1-C/(τ*((K+2:ℕ):ℝ))) g f embed read prep create hE hΔ hℓ hTail₀
    hNorm₀ hNorm₁ hOrth hEig₀ hEig₁ ?_ ?_ ?_ ?_ ?_ ?_
  · exact actual_truncated_creation_codimension_one N K hK hκ s hs.ne'
  · exact actual_prefix_creation_image N K hK s
  · intro z
    rw [actual_prefix_creation_image N K hK s]
    exact actual_creation_coercive_on_exact_finite_low_number_prefix N K hN s hs.ne'
      (prep z) (actual_prefix_has_no_high_coordinates N K hK z)
  · exact fun v=>physical_prefix_projection_identity N (K+2) hK v
  · intro v hv hvE
    have M := actual_physical_prefix_energy_mass P N (K+2) ν L X a b d ħ Ω C v hN
      (by omega) hK hν hL hX ha hb hd hħ hΩ hg (hvE.trans hCap)
    rw [hv] at M
    exact M
  · intro v hv
    have M := actual_moving_guide_spin_squeeze_lower P N ν L X a b d ħ Ω v hN
      hν hL hX ha hb hd hħ hΩ hg
    change (oscillatorExcess τ Bj-Δ^2/(8*τ*j))*normSq v+
      (Δ/(2*j))*normSq (physicalMagneticSqueeze N s *ᵥ v) ≤ energy H v at M
    rw [hv,mul_one] at M
    have h : Δ*normSq (bOp *ᵥ v)=(Δ/(2*j))*normSq (physicalMagneticSqueeze N s *ᵥ v) := by
      unfold bOp normalizedPhysicalSqueeze
      rw [Matrix.smul_mulVec,normSq_scale,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*j)]
      ring
    rwa [h]

#print axioms actual_finite_guide_first_upper_number_cut_lower
end SAQG.Full.Dynamics.DoubleArm
