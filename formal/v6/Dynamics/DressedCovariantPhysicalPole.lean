import Dynamics.DressedCovariantGammaThreshold
import Dynamics.DressedCovariantStaticSymmetry

/-! A genuinely active, resolved physical sideband of the original
shared covariant assembly has positive residue in K/z. The pole
statement is for the actual amplitude quotient, not only its positive
spacelike agreement with a separately defined rational kernel. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Filter Topology SAQG.Quantum
set_option maxHeartbeats 1000000

private theorem covariant_amplitudes_same_quotient_on_real {L : Type*} [Fintype L]
    (E : L→ℝ) (γ g : L→ℂ) (z : ℝ) (hE : ∀ l,0<E l)
    (h : ∀ l,g l=(-Complex.I*(E l:ℂ))*γ l) :
    covariantMeasuredAmplitudeQuotient E g z =
      DressedCovariance.quotient E (fun l => ‖γ l‖^2) z := by
  unfold covariantMeasuredAmplitudeQuotient DressedCovariance.quotient
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [h l,norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (hE l),mul_pow]
  by_cases hz : E l^2+z=0
  · simp [hz]
  · field_simp [(hE l).ne',hz] <;> ring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "K" => (κ×(ι×Copy))
local notation "Site" => (K⊕K)

theorem actual_covariant_positive_isolated_line_survives_contact
    (S : SpectralPort ι) (x a b I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t)
    (i : ActualMountSidebandLabel κ ι) (P : ℝ→ℝ) :
    let E := fun p : ActualMountSidebandLabel κ ι =>
      actualCovariantGammaGap S x a b k p+actualMountVacuumSidebandEnergy Ω p
    let w := actualCovariantGammaWeight S x a b I Ω k ord
    0<w i → ContinuousAt P (-(E i)^2) →
      (∀ j,j≠i → (E j)^2≠(E i)^2) →
      0<2*w i*E i ∧ Tendsto
        (fun z => (z+(E i)^2)*(covariantMeasuredAmplitudeQuotient E
          (actualCovariantLiveCoefficient S x a b I Ω E₀ k ord) z + P z))
        (𝓝[≠] (-(E i)^2)) (𝓝 (2*w i*E i)) := by
  intro E w hw hP hdis
  classical
  have hE (p : ActualMountSidebandLabel κ ι) : 0<E p :=
    add_pos_of_pos_of_nonneg
      (actual_covariant_pair_gap_positive S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2)
      (mul_nonneg (Nat.cast_nonneg _) hΩ.le)
  have hQ (z : ℝ) : covariantMeasuredAmplitudeQuotient E
      (actualCovariantLiveCoefficient S x a b I Ω E₀ k ord) z =
      DressedCovariance.quotient E w z :=
    covariant_amplitudes_same_quotient_on_real E (actualCovariantGamma S x a b I Ω k ord) _
      z hE (actual_covariant_live_coefficient_gap_gamma S x a b I Ω E₀ hI hΩ k ord π hπ)
  refine ⟨mul_pos (mul_pos (by norm_num) hw) (hE i),?_⟩
  simpa only [hQ] using finite_covariant_isolated_line_survives_contact E w i P hP hdis

#print axioms actual_covariant_positive_isolated_line_survives_contact
end SAQG.Full.Dynamics
