import Dynamics.PairSpectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Literal §16 Eq. pole:measure. The internal k variable of one
collective gap y is not an independently translating constituent.
The proper Jacobian is derived before any load average. -/
namespace SAQG.Full.Dynamics.Section16PoleFrequency
open MeasureTheory Filter Set
open scoped Interval Topology
noncomputable section
set_option maxHeartbeats 950000

def quadratic (u : ℝ) : ℝ := 4*u*(1-u)
def denominator (u : ℝ) : ℝ := Real.sqrt (quadratic u)
def internalMomentum (y u : ℝ) : ℝ := (2*u-1)*Real.sqrt y/denominator u
def oscillatorEnergy (y k : ℝ) : ℝ := Real.sqrt (k^2+y)
def oscillatorFrequency (y k : ℝ) : ℝ := 4*(oscillatorEnergy y k)^2

private theorem quadratic_pos {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0<quadratic u := mul_pos (mul_pos (by norm_num) hu.1) (sub_pos.mpr hu.2)

private theorem denominator_pos {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0<denominator u := Real.sqrt_pos.2 (quadratic_pos hu)

private theorem denominator_square {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    denominator u^2=quadratic u := Real.sq_sqrt (quadratic_pos hu).le

theorem momentum_deriv (y u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
    HasDerivAt (internalMomentum y) (2*Real.sqrt y/(denominator u)^3) u := by
  have hq : HasDerivAt quadratic (4*(1-2*u)) u := by
    have h := ((hasDerivAt_id u).const_mul (4:ℝ)).mul
      ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
    convert h using 1
    · funext t
      simp only [quadratic,Pi.mul_apply,Pi.sub_apply,id_eq]
    · simp only [Pi.sub_apply,id_eq]
      ring
  have hd : HasDerivAt denominator (2*(1-2*u)/denominator u) u := by
    have H := (Real.hasDerivAt_sqrt (quadratic_pos hu).ne').comp u hq
    change HasDerivAt denominator ((1/(2*denominator u))*(4*(1-2*u))) u at H
    convert H using 1
    field_simp [(denominator_pos hu).ne']; ring
  have hn : HasDerivAt (fun t : ℝ => (2*t-1)*Real.sqrt y) (2*Real.sqrt y) u := by
    simpa using (((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1).mul_const (Real.sqrt y)
  have H := hn.div hd (denominator_pos hu).ne'
  have hD := denominator_square hu
  change HasDerivAt (internalMomentum y) _ u at H
  convert H using 1
  field_simp [(denominator_pos hu).ne']
  rw [hD]
  unfold quadratic
  ring

theorem energy_at_momentum (y u : ℝ) (hy : 0<y) (hu : u∈Ioo (0:ℝ) 1) :
    oscillatorEnergy y (internalMomentum y u)=Real.sqrt y/denominator u := by
  have hd := denominator_pos hu
  have hd2 := denominator_square hu
  have hE : (internalMomentum y u)^2+y=(Real.sqrt y/denominator u)^2 := by
    unfold internalMomentum
    field_simp [hd.ne']
    rw [hd2,Real.sq_sqrt hy.le]
    unfold quadratic
    ring
  rw [oscillatorEnergy,hE,Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hd.le)]

theorem positive_normalization (y u : ℝ) (hy : 0<y) (hu : u∈Ioo (0:ℝ) 1) :
    (2*Real.sqrt y/(denominator u)^3)/(8*(oscillatorEnergy y (internalMomentum y u))^3)=
    1/(4*y) := by
  have hr := Real.sqrt_pos.2 hy
  rw [energy_at_momentum y u hy hu]
  field_simp [(denominator_pos hu).ne',hr.ne',hy.ne']
  nlinarith [Real.sq_sqrt hy.le]

theorem frequency_chart (y u : ℝ) (hy : 0<y) (hu : u∈Ioo (0:ℝ) 1) :
    oscillatorFrequency y (internalMomentum y u)=y/parameterFraction u := by
  rw [oscillatorFrequency,energy_at_momentum y u hy hu,div_pow,Real.sq_sqrt hy.le,
    denominator_square hu]
  unfold quadratic parameterFraction
  field_simp [hu.1.ne',(sub_pos.mpr hu.2).ne']

theorem momentum_strict_on_unit (y : ℝ) (hy : 0<y) :
    StrictMonoOn (internalMomentum y) (Ioo (0:ℝ) 1) := by
  have hD : DifferentiableOn ℝ (internalMomentum y) (Ioo (0:ℝ) 1) :=
    fun u hu => (momentum_deriv y u hu).differentiableAt.differentiableWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hD.continuousOn
  intro u hu
  rw [interior_Ioo] at hu
  rw [(momentum_deriv y u hu).deriv]
  exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hy)) (pow_pos (denominator_pos hu) _)

theorem momentum_range (y : ℝ) (hy : 0<y) :
    internalMomentum y '' Ioo (0:ℝ) 1 = univ := by
  ext k
  constructor
  · intro _
    exact mem_univ _
  · intro _
    let E := oscillatorEnergy y k
    have hE : 0<E := Real.sqrt_pos.2 (by positivity)
    have hE2 : E^2=k^2+y := Real.sq_sqrt (by positivity)
    have hk : |k|<E := by
      by_contra! h
      have hh := pow_le_pow_left₀ hE.le h 2
      rw [sq_abs,hE2] at hh
      linarith
    let u := (1+k/E)/2
    have hu : u∈Ioo (0:ℝ) 1 := by
      have h := abs_lt.1 hk
      have h₁ : -1<k/E := (lt_div_iff₀ hE).2 (by linarith [h.1])
      have h₂ : k/E<1 := (div_lt_iff₀ hE).2 (by simpa using h.2)
      exact ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
    have hQ : quadratic u=y/E^2 := by
      unfold quadratic u
      field_simp [hE.ne']
      nlinarith [hE2]
    refine ⟨u,hu,?_⟩
    have hDen : denominator u=Real.sqrt y/E := by
      rw [denominator,hQ,Real.sqrt_div hy.le,Real.sqrt_sq hE.le]
    rw [internalMomentum,hDen]
    dsimp [u]
    field_simp [hE.ne',(Real.sqrt_pos.2 hy).ne']
    ring

private theorem oscillator_chart_integrand (y u : ℝ) (hy : 0<y) (hu : u∈Ioo (0:ℝ) 1)
    (b₀ : ℝ→ℝ) :
    |2*Real.sqrt y/(denominator u)^3| •
      (b₀ (oscillatorFrequency y (internalMomentum y u))/
        (8*(oscillatorEnergy y (internalMomentum y u))^3)) =
    b₀ (y/parameterFraction u)/(4*y) := by
  rw [abs_of_pos (div_pos (by positivity) (pow_pos (denominator_pos hu) _)),smul_eq_mul,
    frequency_chart y u hy hu]
  have h := positive_normalization y u hy hu
  calc
    _ = b₀ (y/parameterFraction u)*
      ((2*Real.sqrt y/(denominator u)^3)/(8*(oscillatorEnergy y (internalMomentum y u))^3)) := by ring
    _ = _ := by rw [h]; simp only [div_eq_mul_inv,one_mul]

/-- The actual Eq. pole:measure change of variables, on literal real k
and the original gapped oscillator rather than a guessed spectral weight. -/
theorem oscillator_measure_chart (y : ℝ) (hy : 0<y) (b₀ : ℝ→ℝ) :
    (∫ k : ℝ, b₀ (oscillatorFrequency y k)/(8*(oscillatorEnergy y k)^3)) =
      ∫ u in Ioo (0:ℝ) 1, b₀ (y/parameterFraction u)/(4*y) := by
  let f : ℝ→ℝ := fun k=>b₀ (oscillatorFrequency y k)/(8*(oscillatorEnergy y k)^3)
  have HD (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
      HasDerivWithinAt (internalMomentum y) (2*Real.sqrt y/(denominator u)^3)
       (Ioo 0 1) u := (momentum_deriv y u hu).hasDerivWithinAt
  have H := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo HD
    (momentum_strict_on_unit y hy).injOn f
  rw [momentum_range y hy,Measure.restrict_univ] at H
  rw [H]
  exact setIntegral_congr_fun measurableSet_Ioo (fun u hu=>oscillator_chart_integrand y u hy hu b₀)

theorem oscillator_integrable_iff (y : ℝ) (hy : 0<y) (b₀ : ℝ→ℝ) :
    Integrable (fun k : ℝ => b₀ (oscillatorFrequency y k)/(8*(oscillatorEnergy y k)^3)) ↔
      IntegrableOn (fun u : ℝ => b₀ (y/parameterFraction u)/(4*y)) (Ioo (0:ℝ) 1) := by
  let f : ℝ→ℝ := fun k=>b₀ (oscillatorFrequency y k)/(8*(oscillatorEnergy y k)^3)
  have HD (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) :
      HasDerivWithinAt (internalMomentum y) (2*Real.sqrt y/(denominator u)^3)
       (Ioo 0 1) u := (momentum_deriv y u hu).hasDerivWithinAt
  have H := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo HD
    (momentum_strict_on_unit y hy).injOn f
  rw [momentum_range y hy,integrableOn_univ] at H
  exact H.trans (integrableOn_congr_fun (fun u hu=>oscillator_chart_integrand y u hy hu b₀)
    measurableSet_Ioo)

#print axioms momentum_deriv
#print axioms momentum_range
#print axioms oscillator_measure_chart
#print axioms oscillator_integrable_iff
end
end SAQG.Full.Dynamics.Section16PoleFrequency
