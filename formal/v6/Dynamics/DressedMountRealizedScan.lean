import Dynamics.DressedMountRetardedScan
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The causal scanned tangent is not only a frequency-domain
parameterization: its real part gives a trajectory in the original
finite H_a phase space, with the actual signed-port drive tangent. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1450000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
local notation "A" => Matrix M Copy ℝ

private theorem mounted_pair_contract_single (X : A) (i : M) (j : Copy) :
    mountedFrobenius X (Matrix.single i j (1:ℝ))=X i j := by
  classical
  simp only [mountedFrobenius,Matrix.single_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem canonical_from_mounted_coordinate_flow (I κ E₀ : ℝ) (hI : I≠0)
    (Y π V : ℝ→A)
    (H : ∀ t i j, HasDerivAt (fun u => Y u i j) (π t i j/I) t ∧
      HasDerivAt (fun u => π u i j) (-κ*(Y t i j-V t i j)) t) :
    actualMountCanonicalTrajectory I κ E₀ Y π V := by
  intro t i j
  have hp := (physical_mount_hamiltonian_momentum_variation I κ E₀ hI (Y t) (π t) (V t)
    (Matrix.single i j (1:ℝ))).deriv
  have hy := (mounted_actual_position_variation I κ E₀ (Y t) (π t) (V t)
    (Matrix.single i j (1:ℝ))).deriv
  rw [hp,hy,mounted_pair_contract_single,mounted_pair_contract_single,Matrix.sub_apply,←neg_mul]
  exact H t i j

theorem original_held_mounted_port_is_actual_equilibrium (S : SpectralPort ι)
    (I κ E₀ x a b : ℝ) (hI : I≠0) :
    let V := actualDressedOctetPort S x a b
    actualMountCanonicalTrajectory I κ E₀ (fun _ => V) (fun _ => (0:A)) (fun _ => V) := by
  intro V
  apply canonical_from_mounted_coordinate_flow I κ E₀ hI
  intro t i j
  constructor
  · simpa only [Matrix.zero_apply,zero_div] using hasDerivAt_const t (V i j)
  · simpa only [Matrix.zero_apply,sub_self,mul_zero] using hasDerivAt_const t (0:ℝ)

theorem original_actual_static_mount_unique (S : SpectralPort ι)
    (I κ E₀ x a b : ℝ) (hI : I≠0) (hκ : κ≠0) (Y π : A) :
    let V := actualDressedOctetPort S x a b
    actualMountCanonicalTrajectory I κ E₀ (fun _ => Y) (fun _ => π) (fun _ => V) ↔
      Y=V ∧ π=0 := by
  intro V
  constructor
  · intro H
    constructor
    · ext i j
      have h := (mounted_canonical_variation_gives_velocity I κ E₀ hI
        (fun _ => Y) (fun _ => π) (fun _ => V) H 0 i j).2.unique
          (hasDerivAt_const (0:ℝ) (π i j))
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hκ))
    · ext i j
      have h := (mounted_canonical_variation_gives_velocity I κ E₀ hI
        (fun _ => Y) (fun _ => π) (fun _ => V) H 0 i j).1.unique
          (hasDerivAt_const (0:ℝ) (Y i j))
      simpa only [Matrix.zero_apply] using ((div_eq_zero_iff.mp h).resolve_right hI)
  · rintro ⟨rfl,rfl⟩
    exact original_held_mounted_port_is_actual_equilibrium S I κ E₀ x a b hI

theorem original_actual_dynamical_source_spring_recoil (S : SpectralPort ι)
    (x a b : ℝ) (dr : Fin 3→ℝ) (I κ E₀ : ℝ) (Y π : A) :
    let V := fun t : ℝ => actualDressedOctetPort S (x+t*dr 0) (a+t*dr 1) (b+t*dr 2);
    (- (deriv (fun t : ℝ => classicalActualMountEnergy I κ E₀ Y π (V t)) 0)) =
      κ*mountedFrobenius (Y-V 0) (deriv V 0) := by
  intro V
  have hV : HasDerivAt V (deriv V 0) 0 :=
    actual_port_scan_tangent_at_signed_setting S x a b dr
  rw [(physical_mount_spring_reaction_at_actual_setting I κ E₀ Y π V 0 (deriv V 0) hV).deriv,
    neg_mul,neg_neg]

private theorem real_part_mounted_derivative {f : ℝ→ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun u => (f u).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private theorem mounted_harmonic_is_twice_differentiable (z c : ℂ) :
    ContDiff ℝ 2 (mountedHarmonicTrajectory z c) := by
  change ContDiff ℝ 2 (fun t : ℝ => Complex.exp ((-Complex.I*z)*(t:ℂ))*c)
  have hC : ContDiff ℝ 2 (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  have hL : ContDiff ℝ 2 (fun t : ℝ => (-Complex.I*z)*(t:ℂ)) := contDiff_const.mul hC
  exact hL.cexp.mul contDiff_const

theorem original_actual_port_real_causal_scan_hamilton_trajectory (S : SpectralPort ι)
    (x a b : ℝ) (dr : Fin 3→ℝ) (I κ E₀ Ω : ℝ) (hI : I≠0) (hκ : κ=I*Ω^2)
    (z : ℂ) (hz : 0<z.im) :
    let V₀ := actualDressedOctetPort S x a b
    let Vline := fun t : ℝ => actualDressedOctetPort S (x+t*dr 0) (a+t*dr 1) (b+t*dr 2)
    let f := fun (i : M) (j : Copy) => (deriv Vline 0 i j:ℂ)
    let B := causalMountedScanGain Ω z
    let y := fun (i : M) (j : Copy) => mountedHarmonicTrajectory z (B*f i j)
    let V : ℝ→A := fun t i j => V₀ i j+(mountedHarmonicTrajectory z (f i j) t).re
    let Y : ℝ→A := fun t i j => V₀ i j+(y i j t).re
    let π : ℝ→A := fun t i j => I*(deriv (y i j) t).re
    actualMountCanonicalTrajectory I κ E₀ Y π V := by
  intro V₀ Vline f B y V Y π
  apply canonical_from_mounted_coordinate_flow I κ E₀ hI
  intro t i j
  have hC : ContDiff ℝ 2 (y i j) := mounted_harmonic_is_twice_differentiable _ _
  have hu : HasDerivAt (y i j) (deriv (y i j) t) t :=
    (hC.differentiable (by norm_num) t).hasDerivAt
  have hv : HasDerivAt (deriv (y i j)) (deriv (deriv (y i j)) t) t :=
    (hC.differentiable_deriv_two t).hasDerivAt
  constructor
  · have he : π t i j/I=(deriv (y i j) t).re := by
      unfold π
      field_simp [hI]
    rw [he]
    exact (real_part_mounted_derivative hu).const_add (V₀ i j)
  · have h := (original_actual_signed_port_causal_scan S x a b dr i j I κ Ω hI hκ z hz).2 t
    have hR : I*(deriv (deriv (y i j)) t).re+κ*((y i j t).re-
        (mountedHarmonicTrajectory z (f i j) t).re)=0 := by
      simpa only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re h
    have hπ : HasDerivAt (fun u => π u i j) (I*(deriv (deriv (y i j)) t).re) t :=
      (real_part_mounted_derivative hv).const_mul I
    convert hπ using 1
    unfold Y V
    linarith only [hR]

#print axioms canonical_from_mounted_coordinate_flow
#print axioms original_held_mounted_port_is_actual_equilibrium
#print axioms original_actual_static_mount_unique
#print axioms original_actual_dynamical_source_spring_recoil
#print axioms original_actual_port_real_causal_scan_hamilton_trajectory
end SAQG.Full.Dynamics
