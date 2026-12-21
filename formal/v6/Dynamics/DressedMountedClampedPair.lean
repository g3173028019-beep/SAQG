import Dynamics.DressedDiracMountGraph
import Dynamics.DressedHeldClampedIdentity

/-! Exact source Eq. (dressed:clamp) mode coefficient before summing
over the true mounting states: Dirac phase, scalar normalization, and
actual Y-dependent vacuum amplitude share the identical finite graph. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => ι×Copy
local notation "K" => κ×M

theorem actual_scalar_mount_normalization_sq (S : SpectralPort ι)
    (x a b : ℝ) (k : κ→ℝ) (t : κ) (i : M) :
    (scalarMountNormalization S x a b k (t,i))^2 =
      (2*actualMountMatterEnergy S x a b (k t) i)⁻¹ := by
  simp only [scalarMountNormalization,inv_pow]
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (actual_mount_matter_energy_positive S x a b (k t) i).le)]

theorem actual_dirac_sea_phase_unit_norm (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (p h : K) :
    ‖actualDiracSeaPhase ord p h‖=1 := by
  simp [actualDiracSeaPhase,DressedFiniteSea.fermiSign,norm_mul,norm_pow]

theorem actual_scalar_mount_vacuum_pair_weight
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) :
    let E := actualMountMatterEnergy S x a b (k t)
    let μ := actualMountBodyEigenvalue S x a b
    let w := ‖actualMountContactInSignedFrame S x a b (varianceScale I Ω) i j vacuum n‖^2
    ‖actualScalarPairSidebandState S x a b I Ω k t i j n‖^2=
      ((μ i-μ j)^2/(4*E i*E j))*w := by
  intro E μ w
  have hEi : 0<E i := actual_mount_matter_energy_positive S x a b (k t) i
  have hEj : 0<E j := actual_mount_matter_energy_positive S x a b (k t) j
  simp only [actualScalarPairSidebandState,Finsupp.smul_apply,smul_eq_mul,norm_mul,
    Complex.norm_I,one_mul,mul_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    actual_scalar_mount_normalization_sq]
  change (μ i-μ j)^2*(2*E i)⁻¹*(2*E j)⁻¹*w=((μ i-μ j)^2/(4*E i*E j))*w
  field_simp [hEi.ne',hEj.ne'] <;> ring

theorem actual_dirac_mount_vacuum_pair_weight
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) :
    let μ := actualMountBodyEigenvalue S x a b
    let w := ‖actualMountContactInSignedFrame S x a b (varianceScale I Ω) i j vacuum n‖^2
    ‖actualDiracPairSidebandState S x a b I Ω k ord t i j n‖^2=
      ‖mountedDiracSpinMatrixElement (mountedDiracPlus (k t) (μ i))
        (mountedDiracMinus (k t) (μ j))‖^2*w := by
  intro μ w
  simp only [actualDiracPairSidebandState,mountedResolvedDiracSpin,Sum.elim_inl,Sum.elim_inr,
    Finsupp.smul_apply,smul_eq_mul,norm_mul,actual_dirac_sea_phase_unit_norm,mul_one,mul_pow,μ,w]

theorem original_mounted_clamp_at_actual_number_state
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : K⊕K ≃ Fin (Fintype.card (K⊕K))) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) :
    let E := actualMountMatterEnergy S x a b (k t)
    let w := ‖actualMountContactInSignedFrame S x a b (varianceScale I Ω) i j vacuum n‖^2
    2*(‖actualDiracPairSidebandState S x a b I Ω k ord t i j n‖^2+
      ‖actualScalarPairSidebandState S x a b I Ω k t i j n‖^2)/(E i+E j) =
      (((E i)⁻¹+(E j)⁻¹)/2)*w := by
  intro E w
  let μ := actualMountBodyEigenvalue S x a b
  let d := ‖mountedDiracSpinMatrixElement (mountedDiracPlus (k t) (μ i))
    (mountedDiracMinus (k t) (μ j))‖^2
  have he := actual_held_pair_clamped_numerator (k t) (μ i) (μ j)
    (actual_mount_body_eigenvalue_ne_zero S x a b i) (actual_mount_body_eigenvalue_ne_zero S x a b j)
  change 2*(d+(μ i-μ j)^2/(4*E i*E j))/(E i+E j)=((E i)⁻¹+(E j)⁻¹)/2 at he
  rw [actual_dirac_mount_vacuum_pair_weight,actual_scalar_mount_vacuum_pair_weight]
  change 2*(d*w+(μ i-μ j)^2/(4*E i*E j)*w)/(E i+E j)=(((E i)⁻¹+(E j)⁻¹)/2)*w
  rw [←he]
  simp only [div_eq_mul_inv]
  ring

#print axioms actual_dirac_sea_phase_unit_norm
#print axioms actual_scalar_mount_vacuum_pair_weight
#print axioms original_mounted_clamp_at_actual_number_state
end SAQG.Full.Dynamics
