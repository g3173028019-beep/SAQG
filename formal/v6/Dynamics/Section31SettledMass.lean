import Dynamics.Section31LoadReadback
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Original three:two-masses: a finite settled comparison averages
the very same differential normalized readback in the mass coordinate.
No actuator calibration or pressure–load relation enters the theorem. -/
namespace SAQG.Full.Dynamics.Section31
open Set Filter MeasureTheory Function
open Section16PoleOnset
open scoped Topology
noncomputable section
set_option maxHeartbeats 640000

theorem settled_mass_bracket_is_positive_velocity_average
    (ρ P : ℝ→ℝ) (M s mlo mhi : ℝ)
    (M0 : 0<M) (S : 0<s) (L : mlo<mhi) (H : 4*mhi<s)
    (PC : ContinuousOn P (Icc mlo mhi))
    (D : ∀ m∈Icc mlo mhi, HasDerivAt ρ (-(M*s/(16*Real.pi))*matterVelocity s m*P m) m) :
    (ρ mlo-ρ mhi)/(M*(phi s mlo-phi s mhi)) =
      (∫ m in mlo..mhi, matterVelocity s m*P m)/(∫ m in mlo..mhi, matterVelocity s m) := by
  let a := M*s/(16*Real.pi)
  have A : 0<a := by unfold a; positivity
  have C : Continuous (matterVelocity s) := by unfold matterVelocity; fun_prop
  have I₁ : IntervalIntegrable (matterVelocity s) volume mlo mhi := C.intervalIntegrable _ _
  have I₂ : IntervalIntegrable (fun m=>matterVelocity s m*P m) volume mlo mhi :=
    (C.continuousOn.mul PC).intervalIntegrable_of_Icc L.le
  have D₀ (m : ℝ) (T : m∈Icc mlo mhi) :
      HasDerivAt (fun v=>M*phi s v) (-a*matterVelocity s m) m := by
    have H₀ : 4*m<s := lt_of_le_of_lt (by linarith [T.2]) H
    have Q := (bright_pole_strict_mass_derivatives s m S H₀).1.const_mul M
    convert Q using 1
    unfold a
    ring
  have Q₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t U=>D₀ t (by simpa only [uIcc_of_le L.le] using U)) (I₁.const_mul (-a))
  rw [intervalIntegral.integral_const_mul] at Q₀
  have X : M*(phi s mlo-phi s mhi)=a*(∫ m in mlo..mhi, matterVelocity s m) := by
    linarith only [Q₀]
  have D₁ (m : ℝ) (T : m∈Icc mlo mhi) :
      HasDerivAt ρ (-a*(matterVelocity s m*P m)) m := by
    convert D m T using 1
    unfold a
    ring
  have Q₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t U=>D₁ t (by simpa only [uIcc_of_le L.le] using U)) (I₂.const_mul (-a))
  rw [intervalIntegral.integral_const_mul] at Q₁
  have Z : ρ mlo-ρ mhi=a*(∫ m in mlo..mhi,matterVelocity s m*P m) := by
    linarith only [Q₁]
  rw [Z,X,mul_div_mul_left _ _ A.ne']

theorem settled_pair_mass_contrast_strict_unit
    (ρ P : ℝ→ℝ) (M s mlo mhi : ℝ)
    (M0 : 0<M) (S : 0<s) (L : mlo<mhi) (H : 4*mhi<s)
    (PC : ContinuousOn P (Icc mlo mhi))
    (D : ∀ m∈Icc mlo mhi, HasDerivAt ρ (-(M*s/(16*Real.pi))*matterVelocity s m*P m) m)
    (Q : ∀ m∈Ioo mlo mhi,0<P m ∧ P m<1) :
    let A := (ρ mlo-ρ mhi)/(M*(phi s mlo-phi s mhi))
    0<A ∧ A<1 := by
  intro A
  unfold A
  rw [settled_mass_bracket_is_positive_velocity_average ρ P M s mlo mhi M0 S L H PC D]
  let v := matterVelocity s
  let g := fun m=>v m*P m
  have CV : Continuous v := by unfold v matterVelocity; fun_prop
  have VG (m : ℝ) (T : m∈Ioo mlo mhi) : 0<v m :=
    matterVelocity_pos s m S (by linarith [T.2])
  have IG : IntervalIntegrable g volume mlo mhi :=
    (CV.continuousOn.mul PC).intervalIntegrable_of_Icc L.le
  have IV : IntervalIntegrable v volume mlo mhi := CV.intervalIntegrable _ _
  have Pos (f : ℝ→ℝ) (I : IntervalIntegrable f volume mlo mhi)
      (J : ∀ m∈Ioo mlo mhi,0<f m) : 0<∫ m in mlo..mhi,f m := by
    rw [intervalIntegral.integral_of_le L.le,integral_Ioc_eq_integral_Ioo]
    have E : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioo mlo mhi)] f := by
      filter_upwards [ae_restrict_mem (μ:=volume)
        (measurableSet_Ioo : MeasurableSet (Ioo mlo mhi))] with m U
      exact (J m U).le
    have A0 : 0<volume (Ioo mlo mhi) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 L)
    have I' : IntegrableOn f (Ioo mlo mhi) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le L.le).1 I).mono_set Ioo_subset_Ioc_self
    exact (setIntegral_pos_iff_support_of_nonneg_ae E I').2
      (A0.trans_le (measure_mono (fun m T=>⟨(J m T).ne',T⟩)))
  have V0 := Pos v IV VG
  have G0 := Pos g IG (fun m T=>mul_pos (VG m T) (Q m T).1)
  have E0 := Pos (fun m=>v m-g m) (IV.sub IG)
    (fun m T=>sub_pos.2 (mul_lt_of_lt_one_right (VG m T) (Q m T).2))
  rw [intervalIntegral.integral_sub IV IG] at E0
  exact ⟨div_pos G0 V0,(div_lt_one V0).2 (sub_pos.1 E0)⟩

#print axioms settled_mass_bracket_is_positive_velocity_average
#print axioms settled_pair_mass_contrast_strict_unit

end
end SAQG.Full.Dynamics.Section31
