import Release.Section35MassFamilyObservation

/-! Narrow joining step from the actual integrated divergence slice
and its spatial flux cancellation to the mass-uniform comparison.
Differentiating under the compact slice integral and the ordinary
spatial IBP are explicit classical analytic inputs. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {X : Type*} [MeasurableSpace X]

def integratedMassEnergy (μ : Measure X) (S : ℝ→MassSlice X) (m t : ℝ) : ℝ :=
  ∫ x,massEnergyDensity (S t) m x ∂μ

def integratedMassEnergyRate (μ : Measure X) (S : ℝ→MassSlice X) (m t : ℝ) : ℝ :=
  ∫ x,massEnergyTimeRate (S t) m x ∂μ

/-- Space-dependent coefficients and scalar fields already read from
the same compact physical slice. This structure carries only the
geometric integral and ordinary PDE/IBP prerequisites; it does not
carry a mass-uniform inequality or a mass continuity property. -/
structure ScalarCompactSlabData (μ : Measure X) (S : ℝ→MassSlice X) (m T C L : ℝ) : Prop where
  zeroPast : integratedMassEnergy μ S m 0=0
  energyContinuous : ContinuousOn (integratedMassEnergy μ S m) (Icc 0 T)
  energyDerivative : ∀ t∈Ico (0:ℝ) T,HasDerivWithinAt (integratedMassEnergy μ S m)
    (integratedMassEnergyRate μ S m t) (Ici t) t
  metric : ∀ t∈Ico (0:ℝ) T, ∀ᵐ x ∂μ,sliceMetricControls (S t) C L x
  waveLaw : ∀ t∈Ico (0:ℝ) T, ∀ᵐ x ∂μ,sliceDivergenceLaw (S t) m x
  energyI : ∀ t∈Ico (0:ℝ) T,Integrable (massEnergyDensity (S t) m) μ
  rateI : ∀ t∈Ico (0:ℝ) T,Integrable (massEnergyTimeRate (S t) m) μ
  fluxI : ∀ t∈Ico (0:ℝ) T,Integrable (spatialBoundaryRate (S t)) μ
  forceI : ∀ t∈Ico (0:ℝ) T, Integrable (fun x=>(S t).volume x*((S t).source x)^2) μ
  spatialIBP : ∀ t∈Ico (0:ℝ) T, (∫ x,spatialBoundaryRate (S t) x ∂μ)=0

def original_compact_slab_energy_comparison
    (μ : Measure X) (S : ℝ→MassSlice X) (m T C L B : ℝ) (hm : 0≤m) (hC : 0≤C) (hL : 0≤L)
    (D : ScalarCompactSlabData μ S m T C L)
    (forcing : ∀ t∈Ico (0:ℝ) T, (∫ x,(S t).volume x*((S t).source x)^2 ∂μ)≤B) :
    ZeroPastSlabComparison T (C+1+2*L) B where
  energy := integratedMassEnergy μ S m
  rate := integratedMassEnergyRate μ S m
  zeroPast := D.zeroPast
  continuousEnergy := D.energyContinuous
  derivativeEnergy := D.energyDerivative
  balanceUpper t ht := by
    have E := original_averaged_mass_flux_energy_inequality μ (S t) m C L hm hC hL
      (D.metric t ht) (D.waveLaw t ht) (D.energyI t ht) (D.rateI t ht) (D.fluxI t ht)
      (D.forceI t ht) (D.spatialIBP t ht)
    exact E.trans (add_le_add le_rfl (forcing t ht))

theorem original_compact_slab_integrated_energy_bound
    (E dE : ℝ→ℝ) (T K B : ℝ) (hT : 0≤T) (hK : 0≤K) (hB : 0≤B)
    (E0 : E 0=0) (cont : ContinuousOn E (Icc 0 T))
    (diff : ∀ t∈Ico (0:ℝ) T,HasDerivWithinAt E (dE t) (Ici t) t)
    (rhs : ∀ t∈Ico (0:ℝ) T,dE t≤K*E t+B) :
    (∫ t in Icc 0 T,E t)≤T*gronwallBound 0 K B T := by
  have hI : IntegrableOn E (Icc 0 T) := cont.integrableOn_compact isCompact_Icc
  have hV : IntegrableOn (fun _ : ℝ=>gronwallBound 0 K B T) (Icc 0 T) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have H := setIntegral_mono_on hI hV measurableSet_Icc
    (original_zero_past_slab_gronwall E dE T K B hK hB E0 cont diff rhs)
  rwa [setIntegral_const,Measure.real_def,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT,smul_eq_mul] at H

#print axioms original_compact_slab_energy_comparison
#print axioms original_compact_slab_integrated_energy_bound
end
end SAQG.Release.Section35
