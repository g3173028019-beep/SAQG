import Dynamics.DressedMotionPortJet
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Original §18.09 canonical finite mounting at a fixed resolved
junction. The spring force differentiates the actual loaded port before
taking the harmonic response. The retarded statement is nonresonant. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum Filter
open scoped Matrix Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]
local notation "M" => ι×Copy
local notation "A" => Matrix M Copy ℝ

def mountedFrobenius (P Q : A) : ℝ :=
  ∑ i, ∑ j, P i j*Q i j

def classicalActualMountEnergy (I κ E₀ : ℝ) (Y π V : A) : ℝ :=
  mountedFrobenius π π/(2*I)+(κ/2)*mountedFrobenius (Y-V) (Y-V)+E₀

private def physicalMountEntry (i : M) (j : Copy) : A →L[ℝ] ℝ :=
  ({ toFun := fun T => T i j
     map_add' := by intro X Y; rfl
     map_smul' := by intro s X; rfl } : A →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem mount_entry_hasDerivAt {F : ℝ→A} {X : A} {t : ℝ}
    (h : HasDerivAt F X t) (i : M) (j : Copy) :
    HasDerivAt (fun x => F x i j) (X i j) t :=
  (physicalMountEntry i j).hasFDerivAt.comp_hasDerivAt t h

theorem physical_mount_hamiltonian_momentum_variation (I κ E₀ : ℝ) (hI : I≠0)
    (Y π V δ : A) :
    HasDerivAt (fun t : ℝ => classicalActualMountEnergy I κ E₀ Y (π+t • δ) V)
      (mountedFrobenius π δ/I) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => π+t • δ) δ 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const δ).const_add π
  have h₀ : π+(0:ℝ) • δ=π := by simp
  have hp (i : M) (j : Copy) : HasDerivAt (fun t : ℝ => ((π+t • δ) i j)^2)
      (2*π i j*δ i j) 0 := by
    simpa [h₀] using
      (mount_entry_hasDerivAt h₁ i j).fun_pow 2
  have hs := HasDerivAt.fun_sum (u:=(Finset.univ : Finset M)) fun i _ =>
    HasDerivAt.fun_sum (u:=(Finset.univ:Finset Copy)) fun j _ => hp i j
  have H := ((hs.div_const (2*I)).add_const ((κ/2)*mountedFrobenius (Y-V) (Y-V))).add_const E₀
  have hh : (∑ i : M, ∑ j : Copy, 2*π i j*δ i j)/(2*I)=mountedFrobenius π δ/I := by
    unfold mountedFrobenius
    have h : (∑ i : M, ∑ j : Copy, 2*π i j*δ i j)=2*(∑ i : M, ∑ j : Copy, π i j*δ i j) := by
      simp_rw [mul_assoc,←Finset.mul_sum]
    rw [h]
    field_simp [hI]
  rw [hh] at H
  simpa only [classicalActualMountEnergy,mountedFrobenius,pow_two] using H

theorem physical_mount_spring_reaction_at_actual_setting (I κ E₀ : ℝ) (Y π : A)
    (V : ℝ→A) (t : ℝ) (δ : A) (hV : HasDerivAt V δ t) :
    HasDerivAt (fun s => classicalActualMountEnergy I κ E₀ Y π (V s))
      (-κ*mountedFrobenius (Y-V t) δ) t := by
  have hf : HasDerivAt (fun s => Y-V s) (-δ) t := hV.const_sub Y
  have hs (i : M) (j : Copy) : HasDerivAt (fun s => ((Y-V s) i j)^2)
      (-2*((Y-V t) i j*δ i j)) t := by
    have h := (mount_entry_hasDerivAt hf i j).fun_pow 2
    simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,Matrix.neg_apply,mul_neg,neg_mul,mul_assoc] using h
  have hsum := HasDerivAt.fun_sum (u:=(Finset.univ : Finset M)) fun i _ =>
    HasDerivAt.fun_sum (u:=(Finset.univ:Finset Copy)) fun j _ => hs i j
  let p := (mountedFrobenius π π/(2*I))
  have H := ((HasDerivAt.fun_const_smul (κ/2) hsum).const_add p).add_const E₀
  have hh : (κ/2)*∑ i : M, ∑ j : Copy, -2*((Y-V t) i j*δ i j) =
      -κ*mountedFrobenius (Y-V t) δ := by
    simp_rw [←Finset.mul_sum,mountedFrobenius]
    ring
  have H' : HasDerivAt (fun s => p+(κ/2)*(∑ i : M, ∑ j : Copy, ((Y-V s) i j)^2)+E₀)
      ((κ/2)*∑ i : M, ∑ j : Copy, -2*((Y-V t) i j*δ i j)) t := by
    simpa only [smul_eq_mul] using H
  rw [hh] at H'
  simpa only [classicalActualMountEnergy,mountedFrobenius,p,pow_two] using H'

variable [DecidableEq ι] in
theorem original_zero_load_actual_spring_reaction (S : SpectralPort ι)
    (x a b I κ E₀ : ℝ) (Y π : A) :
    let V := fun t => actualDressedOctetPort S (t*x) (t*a) (t*b)
    let K := actualSignedMountMotion S x a b
    HasDerivAt (fun t : ℝ => classicalActualMountEnergy I κ E₀ Y π (V t))
      (-κ*mountedFrobenius (Y-V 0) (K*V 0)) 0 := by
  intro V K
  exact physical_mount_spring_reaction_at_actual_setting I κ E₀ Y π V 0 (K*V 0)
    (actual_dressed_octet_port_zero_velocity S x a b)

def mountedHarmonicTransfer (Ω : ℝ) (z : ℂ) : ℂ :=
  (Ω:ℂ)^2/((Ω:ℂ)^2-z^2)

theorem physical_mount_harmonic_equation (I κ Ω : ℝ) (hI : I≠0) (hκ : κ=I*Ω^2)
    (z f : ℂ) (hn : (Ω:ℂ)^2-z^2≠0) :
    ∃! y : ℂ, (I:ℂ)*(-z^2)*y+(κ:ℂ)*(y-f)=0 := by
  have hIc : (I:ℂ)≠0 := by exact_mod_cast hI
  have hk : (κ:ℂ)=(I:ℂ)*(Ω:ℂ)^2 := by exact_mod_cast hκ
  let y := mountedHarmonicTransfer Ω z*f
  refine ⟨y,?_,?_⟩
  · rw [hk]
    unfold y mountedHarmonicTransfer
    field_simp [hn]
    ring
  · intro w hw
    rw [hk] at hw
    unfold y mountedHarmonicTransfer
    field_simp [hn]
    have hm : ((Ω:ℂ)^2-z^2)*w=(Ω:ℂ)^2*f := by
      apply mul_left_cancel₀ hIc
      linear_combination hw
    linear_combination hm

#print axioms physical_mount_hamiltonian_momentum_variation
#print axioms physical_mount_spring_reaction_at_actual_setting
#print axioms original_zero_load_actual_spring_reaction
#print axioms physical_mount_harmonic_equation
end SAQG.Full.Dynamics
