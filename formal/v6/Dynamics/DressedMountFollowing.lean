import Dynamics.DressedMountCanonicalFlow

/-! Induced kinetic work of following the *actual* signed port.
The following constraint is a path used to evaluate the kinetic
metric, not a claim that an unconstrained finite oscillator follows
perfectly at every drive rate. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 1250000
variable {ι : Type*} [Fintype ι]
local notation "M" => (ι×Copy)
local notation "A" => Matrix M Copy ℝ

private theorem mountFrob_comm (X Y : A) :
    mountedFrobenius X Y=mountedFrobenius Y X := by
  unfold mountedFrobenius
  simp only [mul_comm]

private theorem mountFrob_smul_left (a : ℝ) (X Y : A) :
    mountedFrobenius (a • X) Y=a*mountedFrobenius X Y := by
  simp only [mountedFrobenius,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

private theorem mountFrob_smul_right (a : ℝ) (X Y : A) :
    mountedFrobenius X (a • Y)=a*mountedFrobenius X Y := by
  rw [mountFrob_comm X, mountFrob_smul_left,mountFrob_comm Y]

private theorem mountFrob_sum_left {B : Type*} [Fintype B] (X : B→A) (Y : A) :
    mountedFrobenius (∑ b,X b) Y=∑ b,mountedFrobenius (X b) Y := by
  simp only [mountedFrobenius,Matrix.sum_apply,Finset.sum_mul]
  trans (∑ i : M,∑ b : B,∑ j : Copy,X b i j*Y i j)
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  · exact Finset.sum_comm

private theorem mountFrob_sum_right {B : Type*} [Fintype B] (X : A) (Y : B→A) :
    mountedFrobenius X (∑ b,Y b)=∑ b,mountedFrobenius X (Y b) := by
  rw [mountFrob_comm X,mountFrob_sum_left]
  exact Finset.sum_congr rfl (fun b _ => mountFrob_comm _ _)

theorem induced_mounted_following_inertia {B : Type*} [Fintype B]
    (I κ E₀ : ℝ) (hI : I≠0) (V : A) (dV : B→A) (w : B→ℝ) :
    let X := ∑ a,w a • dV a
    classicalActualMountEnergy I κ E₀ V (I • X) V =
      (1/2:ℝ)*(∑ a,∑ b,w a*w b*(I*((dV a)ᵀ*dV b).trace))+E₀ := by
  intro X
  have hK : mountedFrobenius (I • X) (I • X)/(2*I)=
      (1/2:ℝ)*(I*mountedFrobenius X X) := by
    rw [mountFrob_smul_left,mountFrob_smul_right]
    field_simp [hI]
  have hS : 0=mountedFrobenius (0:A) (0:A) := by simp [mountedFrobenius]
  unfold classicalActualMountEnergy
  rw [sub_self,←hS,mul_zero,add_zero,hK]
  have hSum : I*mountedFrobenius X X=∑ a,∑ b,w a*w b*(I*((dV a)ᵀ*dV b).trace) := by
    unfold X
    simp_rw [mountFrob_sum_left,mountFrob_sum_right,mountFrob_smul_left,mountFrob_smul_right,
      Finset.mul_sum,mountedFrobenius_trace]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hSum]

section Actual
variable [DecidableEq ι]

def actualSignedMountChart (S : SpectralPort ι) (r : Fin 3→ℝ) : A :=
  actualDressedOctetPort S (r 0) (r 1) (r 2)

theorem actual_signed_mount_chart_analytic (S : SpectralPort ι) (r : Fin 3→ℝ) :
    AnalyticAt ℝ (actualSignedMountChart S) r := by
  have h (j : Fin 3) : AnalyticAt ℝ (fun u : Fin 3→ℝ => u j) r :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) j).analyticAt _
  exact actual_octet_dressed_port_analytic_in_signed_settings S _ _ _ r (h 0) (h 1) (h 2)

def actualSignedMountPartial (S : SpectralPort ι) (r : Fin 3→ℝ) (j : Fin 3) : A :=
  fderiv ℝ (actualSignedMountChart S) r (Pi.single j (1:ℝ))

theorem actual_signed_mount_following_velocity (S : SpectralPort ι)
    (r : ℝ→Fin 3→ℝ) (t : ℝ) (w : Fin 3→ℝ) (hr : HasDerivAt r w t) :
    HasDerivAt (fun s => actualSignedMountChart S (r s))
      (∑ j,w j • actualSignedMountPartial S (r t) j) t := by
  let L := fderiv ℝ (actualSignedMountChart S) (r t)
  have hF : HasFDerivAt (actualSignedMountChart S) L (r t) :=
    (actual_signed_mount_chart_analytic S (r t)).differentiableAt.hasFDerivAt
  have hw : w=∑ j : Fin 3,w j • Pi.single j (1:ℝ) := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single,Ne.symm hj]
    · simp
  have hh : L w=∑ j : Fin 3,w j • actualSignedMountPartial S (r t) j := by
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [map_smul,actualSignedMountPartial,L]
  rw [←hh]
  exact hF.comp_hasDerivAt t hr

theorem original_actual_mounted_following_kinetic_matrix (S : SpectralPort ι) (I κ E₀ : ℝ) (hI : I≠0)
    (r : ℝ→Fin 3→ℝ) (t : ℝ) (w : Fin 3→ℝ) (hr : HasDerivAt r w t) :
    let V := fun s => actualSignedMountChart S (r s)
    let partials := actualSignedMountPartial S (r t)
    let π := I • deriv V t
    classicalActualMountEnergy I κ E₀ (V t) π (V t)=
      (1/2:ℝ)*(∑ j,∑ k,w j*w k*(I*((partials j)ᵀ*(partials k)).trace))+E₀ := by
  intro V partials π
  unfold π
  rw [(actual_signed_mount_following_velocity S r t w hr).deriv]
  exact induced_mounted_following_inertia I κ E₀ hI (V t) partials w

end Actual

theorem finitely_mounted_slow_scan_error (Ω ω q : ℝ) (hΩ : 0<Ω)
    (hq₀ : 0≤q) (hq₁ : q<1) (hω : |ω|≤q*Ω) :
    |Ω^2/(Ω^2-ω^2)-1|≤q^2/(1-q^2) := by
  have hq2 : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq₁) (show 0<1+q by linarith)]
  have hω2 : ω^2≤q^2*Ω^2 := by
    rw [←mul_pow]
    exact sq_le_sq.mpr (hω.trans_eq (abs_of_nonneg (mul_nonneg hq₀ hΩ.le)).symm)
  have hd : 0<Ω^2-ω^2 := by nlinarith [mul_pos (sq_pos_of_pos hΩ) hq2]
  have he : Ω^2/(Ω^2-ω^2)-1=ω^2/(Ω^2-ω^2) := by
    field_simp [hd.ne']
    ring
  rw [he,abs_of_nonneg (div_nonneg (sq_nonneg ω) hd.le)]
  apply (div_le_div_iff₀ hd hq2).mpr
  nlinarith only [hω2]

#print axioms induced_mounted_following_inertia
#print axioms actual_signed_mount_chart_analytic
#print axioms actual_signed_mount_following_velocity
#print axioms original_actual_mounted_following_kinetic_matrix
#print axioms finitely_mounted_slow_scan_error
end SAQG.Full.Dynamics
