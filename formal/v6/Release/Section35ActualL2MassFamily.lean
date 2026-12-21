import Release.Section35ActualCompactSpacetimeL2

/-! A single compact physical observation Hilbert space suffices for
all mass-squared parameters. Zero initial data, ordinary compact-slab
regularity and the same native coefficients are explicit. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {X : Type*} [MeasurableSpace X]

structure CompactObservedSlab (μ : Measure X) (T C L m : ℝ) where
  slices : ℝ→MassSlice X
  physical : ScalarCompactSlabData μ slices m T C L
  observed : AEStronglyMeasurable (observedHalfDensity slices) (compactSlabMeasure μ T)
  totalEnergyI : Integrable (fun z : ℝ×X=>massEnergyDensity (slices z.1) m z.2)
    (compactSlabMeasure μ T)
  totalPositive : ∀ᵐ z : ℝ×X ∂compactSlabMeasure μ T,
    0≤(slices z.1).timeFlux z.2 ∧ 0≤(slices z.1).volume z.2 ∧ 0≤(slices z.1).gradientEnergy z.2

theorem CompactObservedSlab.memL2 {μ : Measure X} [SFinite μ] {T C L m : ℝ}
    (D : CompactObservedSlab μ T C L m) (hm : 0≤m) :
    MemLp (observedHalfDensity D.slices) 2 (compactSlabMeasure μ T) :=
  (original_spacetime_half_density_norm_le_slice_energy μ T m D.slices hm
    D.observed D.totalEnergyI D.totalPositive).choose

def CompactObservedSlab.signal {μ : Measure X} [SFinite μ] {T C L m : ℝ}
    (D : CompactObservedSlab μ T C L m) (hm : 0≤m) :
    Lp ℝ 2 (compactSlabMeasure μ T) :=
  (D.memL2 hm).toLp (observedHalfDensity D.slices)

theorem original_same_chart_signal_bound {μ : Measure X} [SFinite μ]
    {T C L m B : ℝ} (D : CompactObservedSlab μ T C L m)
    (hm : 0≤m) (hT : 0≤T) (hC : 0≤C) (hL : 0≤L) (hB : 0≤B)
    (F : ∀ t∈Ico (0:ℝ) T,(∫ x,(D.slices t).volume x*((D.slices t).source x)^2 ∂μ)≤B) :
    ‖D.signal hm‖^2≤T*gronwallBound 0 (C+1+2*L) B T := by
  obtain ⟨h,E⟩ := original_same_chart_compact_green_L2 μ D.slices m T C L B hm hT hC hL hB
    D.physical F D.observed D.totalEnergyI D.totalPositive
  exact E

theorem original_same_chart_signal_sub {μ : Measure X} [SFinite μ]
    {T C L m n : ℝ} (S D : CompactObservedSlab μ T C L m)
    (V : CompactObservedSlab μ T C L n) (hm : 0≤m) (hn : 0≤n)
    (J : ∀ t x,(D.slices t).volume x=(S.slices t).volume x)
    (J' : ∀ t x,(V.slices t).volume x=(S.slices t).volume x)
    (U : ∀ t x,(D.slices t).value x=(S.slices t).value x-(V.slices t).value x) :
    D.signal hm=S.signal hm-V.signal hn := by
  apply Lp.ext
  filter_upwards [(D.memL2 hm).coeFn_toLp,(S.memL2 hm).coeFn_toLp,(V.memL2 hn).coeFn_toLp,
    Lp.coeFn_sub (S.signal hm) (V.signal hn)] with z hd hs hv hdif
  exact hd.trans ((congrFun (original_half_density_difference S.slices V.slices D.slices J J' U) z).trans
    (hdif.trans (by
      change (S.signal hm) z-(V.signal hn) z=_
      exact congrArg₂ (fun a b : ℝ=>a-b) hs hv)).symm)

private theorem nonneg_zero_past_bound {T K B : ℝ} (hT : 0≤T) (hK : 0≤K) (hB : 0≤B) :
    0≤gronwallBound 0 K B T := by
  have H := (gronwallBound_mono (by norm_num : (0:ℝ)≤0) hB hK) hT
  rwa [gronwallBound_x0] at H

/-- Same retarded source, same native density and compact observation
domain, with difference response solving the actual difference equation.
The difference forcing bound is derived from the nth scalar solution's
energy, not assumed to be Lipschitz in m. -/
theorem original_actual_compact_spacetime_green_mass_observations
    (μ : Measure X) [SFinite μ] (T C L B : ℝ) (hT : 0≤T) (hC : 0≤C) (hL : 0≤L) (hB : 0≤B)
    (S : ∀ m : ℝ,0≤m→CompactObservedSlab μ T C L m)
    (D : ∀ m n : ℝ,0≤m→0≤n→CompactObservedSlab μ T C L m)
    (fs : ∀ m hm t, t∈Ico (0:ℝ) T →
      (∫ x,((S m hm).slices t).volume x*(((S m hm).slices t).source x)^2 ∂μ)≤B)
    (jS : ∀ m n hm hn t x,((S n hn).slices t).volume x=((S m hm).slices t).volume x)
    (jD : ∀ m n hm hn t x,((D m n hm hn).slices t).volume x=((S m hm).slices t).volume x)
    (uD : ∀ m n hm hn t x,((D m n hm hn).slices t).value x=
      ((S m hm).slices t).value x-((S n hn).slices t).value x)
    (fD : ∀ m n hm hn t x,((D m n hm hn).slices t).source x=
      (m-n)*((S n hn).slices t).value x)
    (integrableValue : ∀ n hn t, t∈Ico (0:ℝ) T →
      Integrable (fun x=>((S n hn).slices t).volume x*(((S n hn).slices t).value x)^2) μ) :
    let K := C+1+2*L
    let Q := gronwallBound 0 K B T
    let signal := fun m : ℝ=>(S (max m 0) (le_max_right m 0)).signal (le_max_right m 0)
    (∀ m,‖signal m‖≤Real.sqrt (T*Q)) ∧
      (∀ m n,‖signal m-signal n‖≤Real.sqrt (T*gronwallBound 0 K Q T)*|m-n|) ∧
      StronglyMeasurable signal := by
  intro K Q signal
  have K0 : 0≤K := by dsimp [K]; positivity
  have Q0 : 0≤Q := nonneg_zero_past_bound hT K0 hB
  let V := Real.sqrt (T*gronwallBound 0 K Q T)
  have V0 : 0≤V := Real.sqrt_nonneg _
  have Sqrt : V^2=T*gronwallBound 0 K Q T :=
    Real.sq_sqrt (mul_nonneg hT (nonneg_zero_past_bound hT K0 Q0))
  have pair (m n : ℝ) (hm : 0≤m) (hn : 0≤n) :
      ‖(S m hm).signal hm-(S n hn).signal hn‖≤V*|m-n| := by
    have FT (t : ℝ) (ht : t∈Ico (0:ℝ) T) :
        (∫ x,((D m n hm hn).slices t).volume x*(((D m n hm hn).slices t).source x)^2 ∂μ)
          ≤(m-n)^2*Q := by
      let E := original_compact_slab_energy_comparison μ (S n hn).slices n T C L B hn hC hL
        (S n hn).physical (fs n hn)
      have W := original_zero_past_slab_gronwall E.energy E.rate T K B K0 hB
        E.zeroPast E.continuousEnergy E.derivativeEnergy E.balanceUpper t ⟨ht.1,ht.2.le⟩
      have ctrl : ∀ᵐ x ∂μ,0≤((S n hn).slices t).timeFlux x ∧
          0≤((S n hn).slices t).volume x ∧ 0≤((S n hn).slices t).gradientEnergy x :=
        ((S n hn).physical.metric t ht).mono (fun _ p=>⟨p.1,p.2.1,p.2.2.1⟩)
      rw [show (fun x=>((D m n hm hn).slices t).volume x*(((D m n hm hn).slices t).source x)^2)=
        (fun x=>((S n hn).slices t).volume x*((m-n)*((S n hn).slices t).value x)^2) by
          funext x; rw [fD m n hm hn t x,jD m n hm hn t x,←jS m n hm hn t x]]
      exact (original_mass_difference_force_integral_bound μ ((S n hn).slices t) n (m-n) hn ctrl
        (integrableValue n hn t ht) ((S n hn).physical.energyI t ht)).trans
        (mul_le_mul_of_nonneg_left W (sq_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg V0 (abs_nonneg _))).mp
    rw [←original_same_chart_signal_sub (S m hm) (D m n hm hn) (S n hn) hm hn
      (jD m n hm hn) (jS m n hm hn) (uD m n hm hn),mul_pow,Sqrt,sq_abs]
    have H := original_same_chart_signal_bound (D m n hm hn) hm hT hC hL (by positivity) FT
    change _ ≤ T*gronwallBound 0 K ((m-n)^2*Q) T at H
    rw [original_mass_difference_gronwall_scales] at H
    exact H.trans_eq (by ring)
  have lip (m n : ℝ) : ‖signal m-signal n‖≤V*|m-n| := by
    have H : |max m 0-max n 0|≤|m-n| := by
      simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (m-n))] using abs_max_sub_max_le_max m 0 n 0
    exact (pair _ _ (le_max_right m 0) (le_max_right n 0)).trans (mul_le_mul_of_nonneg_left H V0)
  have CL : LipschitzWith ⟨V,V0⟩ signal := by
    apply LipschitzWith.of_dist_le_mul
    intro m n
    change dist (signal m) (signal n)≤V*dist m n
    simpa only [dist_eq_norm,Real.norm_eq_abs] using lip m n
  refine ⟨fun m=>?_,lip,CL.continuous.stronglyMeasurable⟩
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hT Q0)]
  exact original_same_chart_signal_bound (S (max m 0) (le_max_right m 0)) (le_max_right m 0)
    hT hC hL hB (fs (max m 0) (le_max_right m 0))

#print axioms original_same_chart_signal_bound
#print axioms original_same_chart_signal_sub
#print axioms original_actual_compact_spacetime_green_mass_observations
end
end SAQG.Release.Section35

