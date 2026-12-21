import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! Original §31.5 finite settled-load readback and quadratic harmonic
bookkeeping, without assuming a linear actuator calibration. -/
namespace SAQG.Full.Dynamics.Section31
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000

def secondSecant (f : ℝ→ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  (f x₂-f x₁)/(x₂-x₁) - (f x₁-f x₀)/(x₁-x₀)

def triangularReadback (g : ℝ→ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  (∫ t in x₀..x₁, ((t-x₀)/(x₁-x₀))*g t) +
  ∫ t in x₁..x₂, ((x₂-t)/(x₂-x₁))*g t

/-- Exactly the triangular second-derivative average of the two
settled slopes; no infinitesimal station increments are assumed. -/
theorem actual_second_secant_triangular_integral
    (f f₁ f₂ : ℝ→ℝ) (x₀ x₁ x₂ : ℝ) (A : x₀<x₁) (B : x₁<x₂)
    (D₁ : ∀ t∈Icc x₀ x₂, HasDerivAt f (f₁ t) t)
    (D₂ : ∀ t∈Icc x₀ x₂, HasDerivAt f₁ (f₂ t) t)
    (C : ContinuousOn f₂ (Icc x₀ x₂)) :
    secondSecant f x₀ x₁ x₂=triangularReadback f₂ x₀ x₁ x₂ := by
  have DL (t : ℝ) (T : t ∈ Icc x₀ x₁) :
      HasDerivAt (fun s=>(s-x₀)*f₁ s-f s) ((t-x₀)*f₂ t) t := by
    have V : t∈Icc x₀ x₂ := ⟨T.1,T.2.trans B.le⟩
    have E := (((hasDerivAt_id t).sub_const x₀).mul (D₂ t V)).sub (D₁ t V)
    convert E using 1
    · rfl
    · simp [id_eq]
  have DR (t : ℝ) (T : t ∈ Icc x₁ x₂) :
      HasDerivAt (fun s=>(x₂-s)*f₁ s+f s) ((x₂-t)*f₂ t) t := by
    have V : t∈Icc x₀ x₂ := ⟨A.le.trans T.1,T.2⟩
    have E := (((hasDerivAt_id t).const_sub x₂).mul (D₂ t V)).add (D₁ t V)
    convert E using 1
    · rfl
    · simp [id_eq]
  have IL : IntervalIntegrable (fun t=>(t-x₀)*f₂ t) volume x₀ x₁ :=
    ((continuous_id.sub continuous_const).continuousOn.mul
      (C.mono (Icc_subset_Icc_right B.le))).intervalIntegrable_of_Icc A.le
  have IR : IntervalIntegrable (fun t=>(x₂-t)*f₂ t) volume x₁ x₂ :=
    ((continuous_const.sub continuous_id).continuousOn.mul
      (C.mono (Icc_subset_Icc_left A.le))).intervalIntegrable_of_Icc B.le
  have L := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t T=>DL t (by simpa only [uIcc_of_le A.le] using T)) IL
  have R := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t T=>DR t (by simpa only [uIcc_of_le B.le] using T)) IR
  unfold secondSecant triangularReadback
  have EL : (fun t=>((t-x₀)/(x₁-x₀))*f₂ t)=
      fun t=>(x₁-x₀)⁻¹*((t-x₀)*f₂ t) := by funext t; ring
  have ER : (fun t=>((x₂-t)/(x₂-x₁))*f₂ t)=
      fun t=>(x₂-x₁)⁻¹*((x₂-t)*f₂ t) := by funext t; ring
  rw [EL,ER,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,L,R]
  field_simp [(sub_pos.2 A).ne',(sub_pos.2 B).ne']
  ring

theorem triangular_strict_positive (g : ℝ→ℝ) (x₀ x₁ x₂ : ℝ)
    (A : x₀<x₁) (B : x₁<x₂)
    (C : ContinuousOn g (Icc x₀ x₂)) (P : ∀ t∈Ioo x₀ x₂, 0<g t) :
    0<triangularReadback g x₀ x₁ x₂ := by
  unfold triangularReadback
  rw [intervalIntegral.integral_of_le A.le,intervalIntegral.integral_of_le B.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  have L (t : ℝ) (T : t∈Ioo x₀ x₁) : 0 < ((t-x₀)/(x₁-x₀))*g t :=
    mul_pos (div_pos (sub_pos.2 T.1) (sub_pos.2 A)) (P _ ⟨T.1,T.2.trans B⟩)
  have R (t : ℝ) (T : t∈Ioo x₁ x₂) : 0 < ((x₂-t)/(x₂-x₁))*g t :=
    mul_pos (div_pos (sub_pos.2 T.2) (sub_pos.2 B)) (P _ ⟨A.trans T.1,T.2⟩)
  have IL : IntegrableOn (fun t=>((t-x₀)/(x₁-x₀))*g t) (Ioo x₀ x₁) volume := by
    have F : Continuous (fun t : ℝ=>(t-x₀)/(x₁-x₀)) := by fun_prop
    exact (F.continuousOn.mul
      (C.mono (Icc_subset_Icc_right B.le))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have LR : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioo x₀ x₁)] (fun t=>((t-x₀)/(x₁-x₀))*g t) := by
    filter_upwards [ae_restrict_mem (μ:=volume)
      (measurableSet_Ioo : MeasurableSet (Ioo x₀ x₁))] with t T
    exact (L t T).le
  have RR : 0≤ᵐ[(volume : Measure ℝ).restrict (Ioo x₁ x₂)] (fun t=>((x₂-t)/(x₂-x₁))*g t) := by
    filter_upwards [ae_restrict_mem (μ:=volume)
      (measurableSet_Ioo : MeasurableSet (Ioo x₁ x₂))] with t T
    exact (R t T).le
  have QL : 0<∫ t in Ioo x₀ x₁, ((t-x₀)/(x₁-x₀))*g t := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae LR IL).2
    have J : 0<volume (Ioo x₀ x₁) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 A)
    exact J.trans_le (measure_mono (fun t T=>⟨(L t T).ne',T⟩))
  exact add_pos_of_pos_of_nonneg QL (integral_nonneg_of_ae RR)

/-- The applied static stress and the actuator's compliance are not
used. All normalization is by the measured positive reference curve. -/
theorem actual_settled_load_strict_excess
    (f f₁ f₂ model : ℝ→ℝ) (x₀ x₁ x₂ : ℝ) (A : x₀<x₁) (B : x₁<x₂)
    (D₁ : ∀ t∈Icc x₀ x₂,HasDerivAt f (f₁ t) t)
    (D₂ : ∀ t∈Icc x₀ x₂,HasDerivAt f₁ (f₂ t) t)
    (C : ContinuousOn f₂ (Icc x₀ x₂)) (G : ContinuousOn model (Icc x₀ x₂))
    (M : ∀ t∈Ioo x₀ x₂,0<model t) (P : ∀ t∈Ioo x₀ x₂,model t<f₂ t) :
    1<secondSecant f x₀ x₁ x₂ / triangularReadback model x₀ x₁ x₂ := by
  rw [actual_second_secant_triangular_integral f f₁ f₂ x₀ x₁ x₂ A B D₁ D₂ C]
  rw [lt_div_iff₀ (triangular_strict_positive model x₀ x₁ x₂ A B G M),one_mul]
  have E : triangularReadback (fun t=>f₂ t-model t) x₀ x₁ x₂ =
      triangularReadback f₂ x₀ x₁ x₂-triangularReadback model x₀ x₁ x₂ := by
    unfold triangularReadback
    simp_rw [mul_sub]
    have L : Continuous (fun t : ℝ=>(t-x₀)/(x₁-x₀)) := by fun_prop
    have R : Continuous (fun t : ℝ=>(x₂-t)/(x₂-x₁)) := by fun_prop
    have LF : IntervalIntegrable (fun t => ((t-x₀)/(x₁-x₀))*f₂ t) volume x₀ x₁ :=
      (L.continuousOn.mul (C.mono (Icc_subset_Icc_right B.le))).intervalIntegrable_of_Icc A.le
    have LG : IntervalIntegrable (fun t => ((t-x₀)/(x₁-x₀))*model t) volume x₀ x₁ :=
      (L.continuousOn.mul (G.mono (Icc_subset_Icc_right B.le))).intervalIntegrable_of_Icc A.le
    have RF : IntervalIntegrable (fun t => ((x₂-t)/(x₂-x₁))*f₂ t) volume x₁ x₂ :=
      (R.continuousOn.mul (C.mono (Icc_subset_Icc_left A.le))).intervalIntegrable_of_Icc B.le
    have RG : IntervalIntegrable (fun t => ((x₂-t)/(x₂-x₁))*model t) volume x₁ x₂ :=
      (R.continuousOn.mul (G.mono (Icc_subset_Icc_left A.le))).intervalIntegrable_of_Icc B.le
    rw [intervalIntegral.integral_sub LF LG,intervalIntegral.integral_sub RF RG]
    ring
  have F := triangular_strict_positive (fun t=>f₂ t-model t) x₀ x₁ x₂ A B
    (C.sub G) (fun t T=>sub_pos.2 (P t T))
  exact sub_pos.1 (E ▸ F)

/-- Algebraic identity for the source's quadratic slowly modulated
response. `h₂` is an actual second-harmonic component of the load;
its independent linear feedthrough is not a curvature measurement. -/
theorem actual_quadratic_load_second_harmonic
    (ρ₀ ρ₁ ρ₂ a h₂ θ : ℝ) :
    ρ₀+ρ₁*(a*Real.cos θ+h₂*Real.cos (2*θ))+(ρ₂/2)*(a*Real.cos θ)^2 =
      (ρ₀+ρ₂*a^2/4)+ρ₁*a*Real.cos θ+
        (ρ₂*a^2/4+ρ₁*h₂)*Real.cos (2*θ) := by
  rw [Real.cos_two_mul]
  ring

#print axioms actual_second_secant_triangular_integral
#print axioms triangular_strict_positive
#print axioms actual_settled_load_strict_excess
#print axioms actual_quadratic_load_second_harmonic

end
end SAQG.Full.Dynamics.Section31
