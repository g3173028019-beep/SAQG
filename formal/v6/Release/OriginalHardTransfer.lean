import Release.TransferKernels
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Original §34 ll.9001–9054, actual positive hard partial-wave
cut on s=0. The differentiation interchange is derived from
an explicit mode–energy majorant, not assumed as a hard derivative. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology
namespace SAQG.Release.OriginalHardTransfer
open SAQG.Release.Crossing SAQG.Release.Angular SAQG.Release.TransferKernels

def hardSpinTerm (w : ResolvedWeights) (a : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  w.C j a*directKernel j a t+w.D j a*crossedKernel j a t

def hardTransferDensity (w : ResolvedWeights) (t a : ℝ) : ℝ :=
  ∑' j : ℕ,hardSpinTerm w a j t

def actualHardTransfer {μ : Measure ℝ} (w : ResolvedWeights) (r : ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici r, hardTransferDensity w t a ∂μ

def equalSpinFactor (j : ℕ) : ℝ := (j:ℝ)*((j:ℝ)+1)
def oppositeSpinFactor (j : ℕ) : ℝ := (j:ℝ)*((j:ℝ)+1)-21

def hardSpinMoment (w : ResolvedWeights) (a : ℝ) (j : ℕ) : ℝ :=
  (equalSpinFactor j*w.C j a+oppositeSpinFactor j*w.D j a)/massDen 6 a

theorem original_hard_transfer_spin_at_zero (w : ResolvedWeights) (a : ℝ) (j : ℕ) :
    hardSpinTerm w a j 0 = (w.C j a+w.D j a)/massDen 5 a := by
  unfold hardSpinTerm directKernel crossedKernel massDen
  simp only [zero_div,jacobiShifted_zero,add_zero]
  rw [show a^5=a^4*a by ring]
  simp only [mul_assoc,div_eq_mul_inv,one_mul]
  ring

theorem original_hard_transfer_density_at_zero (w : ResolvedWeights) (a : ℝ) :
    hardTransferDensity w 0 a=totalHardDensity w a := by
  unfold hardTransferDensity totalHardDensity totalWeight
  simp_rw [original_hard_transfer_spin_at_zero,div_eq_mul_inv,tsum_mul_right]

theorem original_hard_transfer_spin_derivative_zero (w : ResolvedWeights) (a : ℝ) (ha : 0<a) (j : ℕ) :
    HasDerivAt (hardSpinTerm w a j) (hardSpinMoment w a j) 0 := by
  have C := (direct_transfer_deriv j a ha).const_mul (w.C j a)
  have D : HasDerivAt (fun t=>w.D j a*crossedKernel j a t)
      (w.D j a*(oppositeSpinFactor j/massDen 6 a)) 0 := by
    by_cases j4 : 4≤j
    · exact (crossed_transfer_deriv j a ha j4).const_mul _
    · rw [w.oppositeMin j a (by omega)]
      simpa only [zero_mul] using hasDerivAt_const (0:ℝ) (0:ℝ)
  have S := C.fun_add D
  have E : w.C j a*(equalSpinFactor j/massDen 6 a)+
      w.D j a*(oppositeSpinFactor j/massDen 6 a)=hardSpinMoment w a j := by
    unfold hardSpinMoment
    rw [add_div]
    ring
  rw [←E]
  exact S

private theorem native_kernel_at_transfer (w : ResolvedWeights) (a t : ℝ) (j : ℕ)
    (ha : 0<a) (hat : 0<a+t) : DifferentiableAt ℝ (hardSpinTerm w a j) t := by
  have J (n β : ℕ) : DifferentiableAt ℝ (fun x=>jacobiShifted n β (x/a)) t := by
    unfold jacobiShifted
    fun_prop
  have C : DifferentiableAt ℝ (directKernel j a) t := (J j 0).div_const _
  have D : DifferentiableAt ℝ (crossedKernel j a) t := by
    unfold crossedKernel
    exact (J (j-4) 8).div (by fun_prop)
      (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ ha.ne')) hat.ne')
  exact (C.const_mul _).add (D.const_mul _)

theorem original_hard_mode_coefficients_summable (w : ResolvedWeights) (a : ℝ) (ha : 0<a)
    (hm : Summable (hardSpinMoment w a)) :
    Summable (fun j=>oppositeSpinFactor j*w.D j a) ∧
      (∑' j,hardSpinMoment w a j)=signedAngular w a/massDen 6 a := by
  have C : Summable (fun j=>equalSpinFactor j*w.C j a) := w.equalWeighted a
  have D0 : ∀ j,hardSpinMoment w a j*massDen 6 a-(equalSpinFactor j*w.C j a)=
      oppositeSpinFactor j*w.D j a := by
    intro j
    unfold hardSpinMoment
    have den : massDen 6 a≠0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ ha.ne')
    rw [div_mul_cancel₀ _ den,add_sub_cancel_left]
  have D : Summable (fun j=>oppositeSpinFactor j*w.D j a) := by
    simpa only [D0] using (hm.mul_right (massDen 6 a)).sub C
  refine ⟨D,?_⟩
  simp only [hardSpinMoment,div_eq_mul_inv,tsum_mul_right,signedAngular]
  rw [C.tsum_add D]
  rfl

/-- Checkable sufficient form of the manuscript's permission to take
one transfer derivative through the hard cut. Only real transfer near
zero is needed for this consequence. The remainder is not constrained. -/
structure TransferDomination (μ : Measure ℝ) (w : ResolvedWeights) (r : ℝ) where
  r_pos : 0<r
  modeBound : ℕ→ℝ→ℝ
  modeSummable : ∀ a∈Ici r,Summable (fun j=>modeBound j a)
  derivativeBound : ∀ a∈Ici r,∀ j,∀ t∈Ioo (-r/2) (r/2),
    ‖deriv (hardSpinTerm w a j) t‖≤modeBound j a
  energyBound : IntegrableOn (fun a=>∑' j,modeBound j a) (Ici r) μ
  C_meas : ∀ j,Measurable (w.C j)
  D_meas : ∀ j,Measurable (w.D j)
  zeroth : IntegrableOn (totalHardDensity w) (Ici r) μ

private theorem hard_mode_derivative_at {μ : Measure ℝ} {w : ResolvedWeights} {r a t : ℝ}
    (P : TransferDomination μ w r) (ha : a∈Ici r) (ht : t∈Ioo (-r/2) (r/2)) :
    HasDerivAt (fun x=>hardTransferDensity w x a) (∑' j,deriv (hardSpinTerm w a j) t) t := by
  have zero : (0:ℝ)∈Ioo (-r/2) (r/2) := ⟨by linarith [P.r_pos],by linarith [P.r_pos]⟩
  have K (j : ℕ) (x : ℝ) (hx : x∈Ioo (-r/2) (r/2)) :
      HasDerivAt (hardSpinTerm w a j) (deriv (hardSpinTerm w a j) x) x :=
    (native_kernel_at_transfer w a x j (P.r_pos.trans_le ha) (by
      have h : r≤a := ha
      linarith [P.r_pos,h,hx.1])).hasDerivAt
  have T : Summable (fun j=>hardSpinTerm w a j 0) := by
    simp_rw [original_hard_transfer_spin_at_zero,div_eq_mul_inv]
    exact (w.hardSum a).mul_right _
  exact hasDerivAt_tsum_of_isPreconnected (P.modeSummable a ha) isOpen_Ioo
    (convex_Ioo _ _).isPreconnected K (P.derivativeBound a ha) zero T ht

theorem original_hard_transfer_signed_moment {μ : Measure ℝ} {w : ResolvedWeights} {r : ℝ}
    (P : TransferDomination μ w r) :
    IntegrableOn (fun a=>signedAngular w a/massDen 6 a) (Ici r) μ ∧
    HasDerivAt (actualHardTransfer (μ:=μ) w r)
      (∫ a in Ici r,signedAngular w a/massDen 6 a ∂μ) 0 ∧
    (∀ a∈Ici r,Summable (fun j=>oppositeSpinFactor j*w.D j a)) := by
  let U : Set ℝ := Ioo (-r/2) (r/2)
  have zero : (0:ℝ)∈U := ⟨by linarith [P.r_pos],by linarith [P.r_pos]⟩
  let D := fun t a=>∑' j,deriv (hardSpinTerm w a j) t
  have D0 (a : ℝ) (ha : a∈Ici r) :
      D 0 a=signedAngular w a/massDen 6 a ∧
        Summable (fun j=>oppositeSpinFactor j*w.D j a) := by
    have E (j : ℕ) : deriv (hardSpinTerm w a j) 0=hardSpinMoment w a j :=
      (original_hard_transfer_spin_derivative_zero w a (P.r_pos.trans_le ha) j).deriv
    have S : Summable (hardSpinMoment w a) := by
      apply Summable.of_norm_bounded (P.modeSummable a ha)
      intro j
      rw [←E]
      exact P.derivativeBound a ha j 0 zero
    have H := original_hard_mode_coefficients_summable w a (P.r_pos.trans_le ha) S
    exact ⟨by simpa only [D,E] using H.2,H.1⟩
  have me (t : ℝ) : Measurable (hardTransferDensity w t) := by
    unfold hardTransferDensity
    apply Measurable.tsum
    intro j
    have C (n β : ℕ) : Measurable (fun a=>jacobiShifted n β (t/a)) := by
      unfold jacobiShifted
      fun_prop
    unfold hardSpinTerm directKernel crossedKernel
    exact ((P.C_meas j).mul ((C j 0).div (by fun_prop))).add
      ((P.D_meas j).mul ((C (j-4) 8).div (by fun_prop)))
  have sm : Measurable (fun a=>signedAngular w a/massDen 6 a) := by
    unfold signedAngular massDen
    apply Measurable.div _ (measurable_const.mul (measurable_id.pow_const (6:ℕ)))
    exact (Measurable.tsum (fun j=>(P.C_meas j).const_mul _)).add
      (Measurable.tsum (fun j=>(P.D_meas j).const_mul _))
  have deq : D 0=ᵐ[μ.restrict (Ici r)](fun a=>signedAngular w a/massDen 6 a) :=
    (ae_restrict_mem measurableSet_Ici).mono (fun a ha=>(D0 a ha).1)
  have B : ∀ᵐ a ∂(μ.restrict (Ici r)),∀ t∈U,‖D t a‖≤∑' j,P.modeBound j a := by
    filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Ici (a:=r))] with a ha
    intro t ht
    have hd := fun j=>P.derivativeBound a ha j t ht
    have sn := (Summable.of_norm_bounded (P.modeSummable a ha) hd).norm
    exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_mono (P.modeSummable a ha) hd)
  have Md : AEStronglyMeasurable (D 0) (μ.restrict (Ici r)) :=
    sm.aestronglyMeasurable.congr deq.symm
  have hInt : IntegrableOn (hardTransferDensity w 0) (Ici r) μ := by
    rw [funext (original_hard_transfer_density_at_zero w)]
    exact P.zeroth
  have funDer : ∀ᵐ a ∂(μ.restrict (Ici r)),∀ t∈U,HasDerivAt (fun t=>hardTransferDensity w t a) (D t a) t := by
    filter_upwards [ae_restrict_mem (μ:=μ) (measurableSet_Ici (a:=r))] with a ha
    exact fun t ht=>hard_mode_derivative_at P ha ht
  obtain ⟨I,H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds zero)
    (Filter.Eventually.of_forall (fun t=>(me t).aestronglyMeasurable)) hInt Md B P.energyBound funDer
  refine ⟨I.congr deq,?_,fun a ha=>(D0 a ha).2⟩
  rwa [integral_congr_ae deq] at H

#print axioms original_hard_transfer_spin_at_zero
#print axioms original_hard_transfer_density_at_zero
#print axioms original_hard_transfer_spin_derivative_zero
#print axioms original_hard_mode_coefficients_summable
#print axioms original_hard_transfer_signed_moment
end SAQG.Release.OriginalHardTransfer
