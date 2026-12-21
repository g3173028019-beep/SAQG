import Dynamics.MovingShearWatsonTail
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory Set Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace SAQG.Full.Dynamics.Section30.Watson

def weightedPower (q : ℝ) (A : ℝ → ℂ) (x : ℝ) : ℂ := ((x^q:ℝ):ℂ)*A x

theorem weighted_power_step {q x : ℝ} (hx : 0<x)
    {A : ℝ → ℂ} {Ap : ℂ} (h : HasDerivAt A Ap x) :
    HasDerivAt (weightedPower q A)
      (((x^(q-1):ℝ):ℂ)*((q:ℂ)*A x+(x:ℂ)*Ap)) x := by
  have hp := Complex.ofRealCLM.hasDerivAt.scomp x
    (Real.hasDerivAt_rpow_const (x:=x) (p:=q) (Or.inl hx.ne'))
  convert hp.mul h using 1
  · funext y; rfl
  · simp only [Complex.ofRealCLM_apply,Function.comp_apply,Complex.ofReal_one,
      Complex.real_smul,Complex.ofReal_mul,mul_one]
    have he : (x:ℂ)*((x^(q-1):ℝ):ℂ)=((x^q:ℝ):ℂ) := by
      rw [← Complex.ofReal_mul,Real.rpow_sub_one hx.ne']
      field_simp [hx.ne']
    rw [mul_add,show ((x^(q-1):ℝ):ℂ)*((x:ℂ)*Ap)=((x^q:ℝ):ℂ)*Ap by rw [←mul_assoc,mul_comm _ (x:ℂ),he]]
    ring

theorem weighted_power_ladder {n k : ℕ} {A : ℕ → ℝ → ℂ} {x : ℝ} (hx : 0<x)
    {a : ℂ} (h : HasDerivAt (A k) a x)
    (ha : A (k+1) x = (((n:ℝ)-1/2-k:ℝ):ℂ)*A k x+(x:ℂ)*a) :
    HasDerivAt (weightedPower ((n:ℝ)-1/2-k) (A k))
      (weightedPower ((n:ℝ)-1/2-(k+1:ℕ)) (A (k+1)) x) x := by
  have he : (n:ℝ)-1/2-(k+1:ℕ) = ((n:ℝ)-1/2-k)-1 := by push_cast; ring
  rw [weightedPower,he,ha]
  exact weighted_power_step hx h

theorem weighted_power_norm {q x : ℝ} (hx : 0<x) (A : ℝ → ℂ) :
    ‖weightedPower q A x‖=x^q*‖A x‖ := by
  simp [weightedPower,norm_mul,abs_of_nonneg (Real.rpow_nonneg hx.le q)]

/-- Near the endpoint the disjoint two ranges k<n and k=n are separated.
The former vanishes and the latter is allowed its integrable singularity. -/
theorem weighted_power_left_boundary {q T C : ℝ} (hq : 0<q) {A : ℝ → ℂ}
    (hA : ∀ x∈Ioo 0 1, ‖A x‖≤C) :
    Tendsto ((weightedPower q A)*phase T) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hle : ∀ᶠ x in 𝓝[>] (0:ℝ), ‖((weightedPower q A)*phase T) x‖ ≤ x^q*C :=
    he.mono fun x hx => by
      simp only [Pi.mul_apply,norm_mul,phase_norm,mul_one,weighted_power_norm hx.1]
      exact mul_le_mul_of_nonneg_left (hA x hx) (Real.rpow_nonneg hx.1.le _)
  have ht : Tendsto (fun x : ℝ => x^q) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousWithinAt (fun x : ℝ => x^q) (Ioi 0) 0 :=
      (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).continuousWithinAt
    simpa [ContinuousWithinAt,Real.zero_rpow hq.ne'] using h
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle
    (by simpa using ht.mul_const C)


theorem weighted_power_tail_bound {q P T C x : ℝ} (hC : 0≤C) (hx : 1≤x) (hP : q-P≤ -2)
    {A : ℝ → ℂ} (ha : ‖A x‖≤C*x^(-P)) :
    ‖weightedPower q A x*phase T x‖≤C*x^(-2:ℝ) := by
  have hxp : 0<x := zero_lt_one.trans_le hx
  rw [norm_mul,phase_norm,mul_one,weighted_power_norm hxp]
  calc
    _ ≤ x^q*(C*x^(-P)) := mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hxp.le _)
    _ = C*x^(q-P) := by rw [sub_eq_add_neg,Real.rpow_add hxp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hP) hC

theorem weighted_power_right_boundary {q P T C : ℝ} (hC : 0≤C) (hP : q-P≤ -2)
    {A : ℝ → ℂ} (ha : ∀ x≥1, ‖A x‖≤C*x^(-P)) :
    Tendsto ((weightedPower q A)*phase T) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ᶠ x in atTop, ‖((weightedPower q A)*phase T) x‖ ≤ C*x^(-2:ℝ) :=
    (eventually_ge_atTop (1:ℝ)).mono fun x hx =>
      weighted_power_tail_bound hC hx hP (T:=T) (ha x hx)
  have HH : Tendsto (fun x : ℝ => x ^ (-2:ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hle
    (by simpa using HH.const_mul C)

theorem weighted_power_integrable {q P T C : ℝ} (hC : 0≤C) (hq : -1<q)
    (hP : q-P≤ -2) {A : ℝ → ℂ}
    (hc : ContinuousOn A (Ioi 0)) (ha : ∀ x∈Ioc 0 1, ‖A x‖≤C)
    (ht : ∀ x≥1, ‖A x‖≤C*x^(-P)) :
    IntegrableOn (fun x => weightedPower q A x*phase T x) (Ioi 0) := by
  have hcont : ContinuousOn (fun x => weightedPower q A x*phase T x) (Ioi 0) := by
    apply ContinuousOn.mul _ (fun x hx => (phase_hasDerivAt T x).continuousAt.continuousWithinAt)
    apply ContinuousOn.mul _ hc
    intro x hx
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const x q (Or.inl (mem_Ioi.mp hx).ne'))).continuousWithinAt
  have small : IntegrableOn (fun x : ℝ => C*x^q) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' hq).const_mul C : IntervalIntegrable
      (fun x : ℝ => C*x^q) volume 0 1).1
  have hms := (hcont.mono (Ioc_subset_Ioi_self : Ioc (0:ℝ) 1 ⊆ Ioi 0)).aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have hsmall : IntegrableOn (fun x => weightedPower q A x*phase T x) (Ioc 0 1) := by
    apply small.mono' hms
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    simp only [norm_mul,phase_norm,mul_one,weighted_power_norm hx.1]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (ha x hx) (Real.rpow_nonneg hx.1.le _)
  have hbig : IntegrableOn (fun x => weightedPower q A x*phase T x) (Ioi 1) := by
    have g : IntegrableOn (fun x : ℝ => C*x^(-2:ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).const_mul _
    have hmt := (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable (μ:=volume) measurableSet_Ioi
    apply g.mono' hmt
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx =>
      weighted_power_tail_bound hC (le_of_lt hx) hP (ht x (le_of_lt hx)))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
  exact hsmall.union hbig

#print axioms weighted_power_right_boundary
#print axioms weighted_power_integrable
#print axioms weighted_power_step
#print axioms weighted_power_ladder
#print axioms weighted_power_norm
#print axioms weighted_power_left_boundary
end SAQG.Full.Dynamics.Section30.Watson
