import Gravity.Section08ChartedContinuumPairing

/-! The actual continuum error across a partition of normal charts
does not grow with the number of balls. Jacobian covariance returns
each absolute test weight to the same physical measure; the
partition identity then adds exactly one copy of the test. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

structure ActualDensityPartitionChart (g : ComponentField) (C r Jb : ℝ) where
  g' : ComponentField
  Ψ : Coord→Coord
  A : Set Coord
  w : Coord→ℝ
  meas : MeasurableSet A
  inj : InjOn Ψ A
  img : MeasurableSet (Ψ '' A)
  geom : ∀ x∈A,ActualDensityChartOverlap g g' Ψ x
  jacobian : ∀ x∈A,|(fderiv ℝ Ψ x).det|≤Jb
  local_error : ∀ y∈Ψ '' A,|actualSmoothCoordinateCurvatureDensity g' y-backgroundLinearizedDensity g' y|≤C*r^2
  idensity : IntegrableOn (fun y=>w y*actualSmoothCoordinateCurvatureDensity g' y) (Ψ '' A)
  ilinear : IntegrableOn (fun y=>w y*backgroundLinearizedDensity g' y) (Ψ '' A)
  itest : IntegrableOn w (Ψ '' A)
  ipullback : IntegrableOn (fun x=>w (Ψ x)) A
  ijacobian : IntegrableOn (fun x=>|(fderiv ℝ Ψ x).det| * |w (Ψ x)|) A
  support : Function.support w ⊆ Ψ '' A
  original_density_integrable : IntegrableOn (fun x=>w (Ψ x)*actualSmoothCoordinateCurvatureDensity g x) A

def ActualDensityPartitionChart.sourceTest {g : ComponentField} {C r Jb : ℝ}
    (D : ActualDensityPartitionChart g C r Jb) : Coord→ℝ :=
  D.A.indicator (D.w ∘ D.Ψ)

def ActualDensityPartitionChart.linearBulk {g : ComponentField} {C r Jb : ℝ}
    (D : ActualDensityPartitionChart g C r Jb) : ℝ :=
  ∫ y,D.w y*backgroundLinearizedDensity D.g' y

theorem actual_atlas_curvature_density_partition_remainder
    {I : Type} [Fintype I] (g : ComponentField) (φ : Coord→ℝ) (C r Jb : ℝ)
    (hC : 0≤C) (D : I→ActualDensityPartitionChart g C r Jb)
    (ρ : I→Coord→ℝ) (hρ : ∀ i x,0≤ρ i x)
    (matchTest : ∀ i x,(D i).sourceTest x=ρ i x*φ x)
    (partition : ∀ x,φ x≠0→∑ i : I,ρ i x=1) :
    |(∑ i : I,(D i).linearBulk)-(∫ x,φ x*actualSmoothCoordinateCurvatureDensity g x)|≤
      C*r^2*Jb*(∫ x,|φ x|) := by
  let a := fun i=>∫ x in (D i).A,(D i).w ((D i).Ψ x)*actualSmoothCoordinateCurvatureDensity g x
  let m := fun i=>∫ x in (D i).A,|(D i).w ((D i).Ψ x)|
  have Q (i : I) : |a i-(D i).linearBulk|≤C*r^2*Jb*(m i) := by
    let d := D i
    have H := actual_weighted_chart_density_error_in_physical_coordinates g d.g' d.Ψ d.A d.meas d.inj
      d.img d.geom d.w C r Jb hC d.jacobian d.local_error d.idensity d.ilinear d.itest d.ipullback d.ijacobian
    have E : (∫ y in d.Ψ '' d.A,d.w y*backgroundLinearizedDensity d.g' y)=d.linearBulk := by
      unfold ActualDensityPartitionChart.linearBulk
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have N : d.w y=0 := by
        by_contra B
        exact hy (d.support B)
      rw [N,zero_mul]
    rw [E] at H
    exact H
  have cols (x : Coord) : ∑ i : I,(D i).sourceTest x=φ x := by
    simp only [matchTest,←Finset.sum_mul]
    by_cases x0 : φ x=0
    · rw [x0,mul_zero]
    · rw [partition x x0,one_mul]
  have colsAbs (x : Coord) : ∑ i : I,|(D i).sourceTest x|=|φ x| := by
    simp only [matchTest,abs_mul,abs_of_nonneg (hρ _ _),←Finset.sum_mul]
    by_cases x0 : φ x=0
    · rw [x0,abs_zero,mul_zero]
    · rw [partition x x0,one_mul]
  have iA (i : I) : Integrable (fun x=>(D i).sourceTest x*actualSmoothCoordinateCurvatureDensity g x) := by
    let d := D i
    have equality : (fun x=>d.sourceTest x*actualSmoothCoordinateCurvatureDensity g x)=
        d.A.indicator (fun x=>d.w (d.Ψ x)*actualSmoothCoordinateCurvatureDensity g x) := by
      funext x
      by_cases hx : x∈d.A
      · simp [ActualDensityPartitionChart.sourceTest,hx]
      · simp [ActualDensityPartitionChart.sourceTest,hx]
    rw [equality]
    exact d.original_density_integrable.integrable_indicator d.meas
  have iM (i : I) : Integrable (fun x=>|(D i).sourceTest x|) := by
    let d := D i
    have equality : (fun x=>|d.sourceTest x|)=d.A.indicator (fun x=>|d.w (d.Ψ x)|) := by
      funext x
      by_cases hx : x∈d.A
      · simp [ActualDensityPartitionChart.sourceTest,hx]
      · simp [ActualDensityPartitionChart.sourceTest,hx]
    rw [equality]
    have A : IntegrableOn (fun x=>|d.w (d.Ψ x)|) d.A := d.ipullback.abs
    exact A.integrable_indicator d.meas
  have aeq (i : I) : a i=∫ x,(D i).sourceTest x*actualSmoothCoordinateCurvatureDensity g x := by
    let d := D i
    change (∫ x in d.A,d.w (d.Ψ x)*actualSmoothCoordinateCurvatureDensity g x)=_
    rw [←integral_indicator d.meas]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      by_cases hx : x∈d.A <;> simp [d,ActualDensityPartitionChart.sourceTest,hx])
  have meq (i : I) : m i=∫ x,|(D i).sourceTest x| := by
    let d := D i
    change (∫ x in d.A,|d.w (d.Ψ x)|)=_
    rw [←integral_indicator d.meas]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x=>by
      by_cases hx : x∈d.A <;> simp [d,ActualDensityPartitionChart.sourceTest,hx])
  have A0 : (∑ i : I,a i)=∫ x,φ x*actualSmoothCoordinateCurvatureDensity g x := by
    simp only [aeq]
    rw [←integral_finsetSum _ (fun i _=>iA i)]
    simp only [←Finset.sum_mul,cols]
  have M0 : (∑ i : I,m i)=∫ x,|φ x| := by
    simp only [meq]
    rw [←integral_finsetSum _ (fun i _=>iM i)]
    simp only [colsAbs]
  rw [←A0,←Finset.sum_sub_distrib]
  calc
    _≤∑ i : I,|(D i).linearBulk-a i| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ i : I,C*r^2*Jb*(m i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_sub_comm]
      exact Q i
    _=_ := by rw [←Finset.mul_sum,M0]

#print axioms actual_atlas_curvature_density_partition_remainder
end
end SAQG.Sections.Gravity.ReggeInterpolation
