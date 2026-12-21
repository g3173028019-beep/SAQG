import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Original §35 compact-slab energy, same sign (Box_g − m) where m is
the mass squared. In orthogonal time slices a = J/lapse²,
the spatial gradient energy uses b = J h⁻¹, and J is the physical
volume weight. This proves the mass-uniform estimate from the actual
slice divergence/flux inputs, rather than assuming uniformity of the
standard Green theorem. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000

/-- A single smooth-field jet on a spatial slice, in an orthogonally
transported chart. The gradient energy is b(du,du), its metric rate is
∂t b(du,du), and the cross term is b(du,dv). The spatial divergence
div(b du) is before division by the volume weight.
The next-slice integral derivative and spatial integration by parts
are stated explicitly in the averaged theorem. -/
structure MassSlice (X : Type*) where
  value : X→ℝ
  velocity : X→ℝ
  acceleration : X→ℝ
  source : X→ℝ
  timeFlux : X→ℝ
  timeFluxRate : X→ℝ
  volume : X→ℝ
  volumeRate : X→ℝ
  gradientEnergy : X→ℝ
  gradientRate : X→ℝ
  gradientCross : X→ℝ
  spatialDiv : X→ℝ

def massEnergyDensity {X : Type*} (S : MassSlice X) (m : ℝ) (x : X) : ℝ :=
  S.timeFlux x*(S.velocity x)^2+S.gradientEnergy x+(m+1)*S.volume x*(S.value x)^2

def massEnergyTimeRate {X : Type*} (S : MassSlice X) (m : ℝ) (x : X) : ℝ :=
  S.timeFluxRate x*(S.velocity x)^2+2*S.timeFlux x*S.velocity x*S.acceleration x+
  S.gradientRate x+2*S.gradientCross x+(m+1)*S.volumeRate x*(S.value x)^2+
  2*(m+1)*S.volume x*S.value x*S.velocity x

def massEnergyBalance {X : Type*} (S : MassSlice X) (m : ℝ) (x : X) : ℝ :=
  -S.timeFluxRate x*(S.velocity x)^2+S.gradientRate x+(m+1)*S.volumeRate x*(S.value x)^2+
  2*S.volume x*S.value x*S.velocity x-2*S.volume x*S.source x*S.velocity x

def spatialBoundaryRate {X : Type*} (S : MassSlice X) (x : X) : ℝ :=
  2*(S.velocity x*S.spatialDiv x+S.gradientCross x)

def sliceDivergenceLaw {X : Type*} (S : MassSlice X) (m : ℝ) (x : X) : Prop :=
  -(S.timeFluxRate x*S.velocity x+S.timeFlux x*S.acceleration x)+S.spatialDiv x-
    m*S.volume x*S.value x = S.volume x*S.source x

/-- Exact cancellation of the scalar mass flux, before integrating the
spatial divergence. No large-mass error is absorbed into a constant. -/
theorem original_mass_slice_balance_exact {X : Type*} (S : MassSlice X) (m : ℝ) (x : X)
    (h : sliceDivergenceLaw S m x) :
    massEnergyTimeRate S m x=massEnergyBalance S m x+spatialBoundaryRate S x := by
  unfold sliceDivergenceLaw at h
  unfold massEnergyTimeRate massEnergyBalance spatialBoundaryRate
  linear_combination (-2*S.velocity x)*h

theorem original_mass_slice_uniform_upper {X : Type*} (S : MassSlice X)
    (m C L : ℝ) (hm : 0≤m) (_hC : 0≤C) (hL : 0≤L) (x : X)
    (ha : 0≤S.timeFlux x) (hJ : 0≤S.volume x)
    (hG : 0≤S.gradientEnergy x)
    (hrA : -S.timeFluxRate x≤C*S.timeFlux x)
    (hrG : S.gradientRate x≤C*S.gradientEnergy x)
    (hrJ : S.volumeRate x≤C*S.volume x)
    (hJA : S.volume x≤L*S.timeFlux x) :
    massEnergyBalance S m x ≤ (C+1+2*L)*massEnergyDensity S m x+
      S.volume x*(S.source x)^2 := by
  have m1 : 0≤m+1 := by linarith
  have uMass : S.volume x*(S.value x)^2≤(m+1)*S.volume x*(S.value x)^2 := by
    nlinarith only [mul_nonneg hm (mul_nonneg hJ (sq_nonneg (S.value x)))]
  have velocity : S.volume x*(S.velocity x)^2≤L*S.timeFlux x*(S.velocity x)^2 :=
    mul_le_mul_of_nonneg_right hJA (sq_nonneg _)
  have B1 : -S.timeFluxRate x*(S.velocity x)^2≤C*S.timeFlux x*(S.velocity x)^2 :=
    mul_le_mul_of_nonneg_right hrA (sq_nonneg _)
  have B2 : (m+1)*S.volumeRate x*(S.value x)^2≤(m+1)*(C*S.volume x)*(S.value x)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrJ m1) (sq_nonneg _)
  have UF : 2*S.volume x*S.value x*S.velocity x≤
      S.volume x*(S.value x)^2+S.volume x*(S.velocity x)^2 := by
    nlinarith only [mul_nonneg hJ (sq_nonneg (S.value x-S.velocity x))]
  have FF : -(2*S.volume x*S.source x*S.velocity x)≤
      S.volume x*(S.source x)^2+S.volume x*(S.velocity x)^2 := by
    nlinarith only [mul_nonneg hJ (sq_nonneg (S.source x+S.velocity x))]
  have H1 : 0≤S.timeFlux x*(S.velocity x)^2 := mul_nonneg ha (sq_nonneg _)
  have H2 : 0≤(m+1)*S.volume x*(S.value x)^2 := by positivity
  unfold massEnergyDensity massEnergyBalance
  nlinarith only [B1,hrG,B2,UF,FF,uMass,velocity,H1,H2,hG,
    mul_nonneg (show 0≤2*L by positivity) H2,mul_nonneg (show 0≤2*L by positivity) hG]

/-- Mass-independent geometry constants for the genuine coefficients
a,b,J. In a compact positive spatial chart they are the relative
time-variation bounds and lapse bound, not a bound on the solution. -/
def sliceMetricControls {X : Type*} (S : MassSlice X) (C L : ℝ) (x : X) : Prop :=
  0≤S.timeFlux x ∧ 0≤S.volume x ∧ 0≤S.gradientEnergy x ∧
  -S.timeFluxRate x≤C*S.timeFlux x ∧ S.gradientRate x≤C*S.gradientEnergy x ∧
  S.volumeRate x≤C*S.volume x ∧ S.volume x≤L*S.timeFlux x

theorem original_averaged_mass_flux_energy_inequality {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : MassSlice X) (m C L : ℝ) (hm : 0≤m) (hC : 0≤C) (hL : 0≤L)
    (coeff : ∀ᵐ x ∂μ, sliceMetricControls S C L x)
    (physical : ∀ᵐ x ∂μ, sliceDivergenceLaw S m x)
    (energyI : Integrable (massEnergyDensity S m) μ)
    (rateI : Integrable (massEnergyTimeRate S m) μ)
    (fluxI : Integrable (spatialBoundaryRate S) μ)
    (forceI : Integrable (fun x=>S.volume x*(S.source x)^2) μ)
    (noBoundary : (∫ x,spatialBoundaryRate S x ∂μ)=0) :
    (∫ x,massEnergyTimeRate S m x ∂μ) ≤
      (C+1+2*L)*(∫ x,massEnergyDensity S m x ∂μ)+(∫ x,S.volume x*(S.source x)^2 ∂μ) := by
  have H : (fun x=>massEnergyTimeRate S m x-spatialBoundaryRate S x) =ᵐ[μ] massEnergyBalance S m := by
    filter_upwards [physical] with x P
    rw [original_mass_slice_balance_exact S m x P,add_sub_cancel_right]
  have bI := (rateI.sub fluxI).congr H
  have E : (∫ x,massEnergyTimeRate S m x ∂μ)=(∫ x,massEnergyBalance S m x ∂μ) := by
    have F := integral_congr_ae H
    rw [integral_sub rateI fluxI,noBoundary,sub_zero] at F
    exact F
  rw [E,←integral_const_mul,←integral_add (energyI.const_mul _) forceI]
  apply integral_mono_ae bI ((energyI.const_mul _).add forceI)
  filter_upwards [coeff] with x hx
  obtain ⟨A,J,G,Ar,Gr,Jr,Ja⟩ := hx
  exact original_mass_slice_uniform_upper S m C L hm hC hL x A J G Ar Gr Jr Ja

/-- One-sided energy comparison for a time-independent source-norm
envelope. The estimate includes mass zero, with identical constants. -/
theorem original_zero_past_slab_gronwall
    (E dE : ℝ→ℝ) (T C B : ℝ) (hC : 0≤C) (hB : 0≤B)
    (E0 : E 0=0) (cont : ContinuousOn E (Icc 0 T))
    (diff : ∀ t∈Ico (0:ℝ) T,HasDerivWithinAt E (dE t) (Ici t) t)
    (force : ∀ t∈Ico (0:ℝ) T,dE t≤C*E t+B) :
    ∀ t∈Icc (0:ℝ) T,E t≤gronwallBound 0 C B T := by
  intro t ht
  have H := le_gronwallBound_of_liminf_deriv_right_le cont
    (fun s hs _ h=>(diff s hs).liminf_right_slope_le h) E0.le force t ht
  simpa only [sub_zero] using H.trans
    ((gronwallBound_mono (by norm_num : 0≤(0:ℝ)) hB hC)
      (show t-0≤T by simpa using ht.2))

#print axioms original_mass_slice_balance_exact
#print axioms original_mass_slice_uniform_upper
#print axioms original_averaged_mass_flux_energy_inequality
#print axioms original_zero_past_slab_gronwall
end
end SAQG.Release.Section35
