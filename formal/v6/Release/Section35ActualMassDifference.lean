import Release.Section35ActualOrthogonalEnergyChart

/-! Difference of two zero-past massive scalar responses on the same
metric. The source is exactly (m−n)u_n, with its force norm bounded by
the already controlled single response energy. The mass parameter is
the original mass square, not an independent inserted potential. -/
namespace SAQG.Release.Section35
open Set Filter MeasureTheory Finset Matrix
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def originalMetricFlux (G : SpaceTimeChart→MetricComponents) (i : Fin 4)
    (u : SpaceTimeChart→ℝ) (x : SpaceTimeChart) : ℝ :=
  ∑ j : Fin 4,inverseFluxCoefficient G i j x*coordinatePartial j u x

private theorem coordinatePartial_difference (i : Fin 4) (u v : SpaceTimeChart→ℝ)
    (x : SpaceTimeChart) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    coordinatePartial i (fun y=>u y-v y) x=coordinatePartial i u x-coordinatePartial i v x := by
  unfold coordinatePartial
  rw [fderiv_fun_sub hu hv]
  rfl

theorem original_metric_flux_difference (G : SpaceTimeChart→MetricComponents)
    (u v : SpaceTimeChart→ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (i : Fin 4) :
    originalMetricFlux G i (fun y=>u y-v y)=fun x=>originalMetricFlux G i u x-originalMetricFlux G i v x := by
  funext x
  unfold originalMetricFlux
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _=>by rw [coordinatePartial_difference j u v x (hu x) (hv x),mul_sub])

theorem original_physical_scalar_mass_difference (G : SpaceTimeChart→MetricComponents)
    (u v f : SpaceTimeChart→ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (m n : ℝ) (x : SpaceTimeChart)
    (Au : ∀ i,DifferentiableAt ℝ (originalMetricFlux G i u) x)
    (Av : ∀ i,DifferentiableAt ℝ (originalMetricFlux G i v) x)
    (Eu : physicalScalarWave G m u x=f x)
    (Ev : physicalScalarWave G n v x=f x) :
    physicalScalarWave G m (fun y=>u y-v y) x=(m-n)*v x := by
  change (∑ i,coordinatePartial i (originalMetricFlux G i (fun y=>u y-v y)) x) /
      physicalVolumeFactor G x-m*(u x-v x)=(m-n)*v x
  change (∑ i,coordinatePartial i (originalMetricFlux G i u) x)/physicalVolumeFactor G x-
    m*u x=f x at Eu
  change (∑ i,coordinatePartial i (originalMetricFlux G i v) x)/physicalVolumeFactor G x-
    n*v x=f x at Ev
  simp_rw [original_metric_flux_difference G u v hu hv,
    coordinatePartial_difference _ _ _ x (Au _) (Av _)]
  rw [Finset.sum_sub_distrib,sub_div]
  linarith only [Eu,Ev]

theorem original_mass_difference_force_energy_bound {X : Type*} (S : MassSlice X)
    (n d : ℝ) (hn : 0≤n) (x : X)
    (hA : 0≤S.timeFlux x) (hJ : 0≤S.volume x) (hB : 0≤S.gradientEnergy x) :
    S.volume x*(d*S.value x)^2≤d^2*massEnergyDensity S n x := by
  have U : S.volume x*(S.value x)^2≤massEnergyDensity S n x := by
    unfold massEnergyDensity
    nlinarith only [mul_nonneg hA (sq_nonneg (S.velocity x)),hB,
      mul_nonneg hn (mul_nonneg hJ (sq_nonneg (S.value x)))]
  exact (show S.volume x*(d*S.value x)^2=d^2*(S.volume x*(S.value x)^2) by ring).le.trans
    (mul_le_mul_of_nonneg_left U (sq_nonneg d))

theorem original_mass_difference_force_integral_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S : MassSlice X) (n d : ℝ) (hn : 0≤n)
    (controls : ∀ᵐ x ∂μ, 0≤S.timeFlux x ∧ 0≤S.volume x ∧ 0≤S.gradientEnergy x)
    (hU : Integrable (fun x=>S.volume x*(S.value x)^2) μ)
    (hE : Integrable (massEnergyDensity S n) μ) :
    (∫ x,S.volume x*(d*S.value x)^2 ∂μ)≤d^2*(∫ x,massEnergyDensity S n x ∂μ) := by
  have U : Integrable (fun x=>S.volume x*(d*S.value x)^2) μ := by
    refine (hU.const_mul (d^2)).congr (ae_of_all _ fun x=>?_ )
    change d^2*(S.volume x*(S.value x)^2)=S.volume x*(d*S.value x)^2
    ring
  rw [←integral_const_mul]
  exact integral_mono_ae U (hE.const_mul _) (controls.mono (fun x h=>
    original_mass_difference_force_energy_bound S n d hn x h.1 h.2.1 h.2.2))

#print axioms original_metric_flux_difference
#print axioms original_physical_scalar_mass_difference
#print axioms original_mass_difference_force_energy_bound
#print axioms original_mass_difference_force_integral_bound
end
end SAQG.Release.Section35
