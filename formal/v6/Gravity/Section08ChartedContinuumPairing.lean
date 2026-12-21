import Gravity.Section08UniformPhysicalDensity
import Gravity.Section08ActualDensityRechart

/-! The actual normal-chart local Taylor density has exactly the same
center inverse and volume factor as the adaptive flat cochain. A
weighted integral of its error returns to the physical chart with
its true Jacobian, making the bound add under a partition of unity. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes Matrix
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1850000

theorem actual_background_coordinate_inverse :
    coordinateMetricInverse backgroundGram=(inverseBackground : Matrix4) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  change (∑ k : Fin 4,inverseBackground i k*backgroundGram k j)=(1:Matrix4) i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_four,backgroundGram_apply,inverseBackground,
      lorentz,d4,axis,tilt,Matrix.one_apply]

def backgroundLinearizedDensity (g : ComponentField) (x : Coord) : ℝ :=
  invariantVolumeFactor*classicalFlatScalar inverseBackground (fun y i j=>g y i j-backgroundGram i j) x

def localActualDensityErrorConstant (Q D B γ : ℝ) : ℝ :=
  let M := Real.sqrt (96*Q^4)
  let K := 96*Q^4/γ
  let I := 16*K^2*D
  let W := 96*Q^3*D/(2*Real.sqrt γ)
  16*(M*K*(1920*K^2*D^2)+M*K*(48*I*B)+M*I*(48*K*B)+W*K*(48*K*B))

theorem actual_local_density_error_exact_cochain_center
    (g : ComponentField) (x : Coord) (Q D B γ r : ℝ)
    (hQ : 1≤Q) (hD : 0≤D) (hB : 0≤B) (hγ : 0<γ) (hr : 0≤r)
    (gS : ∀ q i j,g q i j=g q j i)
    (center : (g 0 : Matrix4)=backgroundGram)
    (centerMargin : 2*γ≤ -backgroundGram.det)
    (marginSmall : 96*Q^3*D*r^2≤γ)
    (h₀ : ∀ i j, |g 0 i j|≤Q) (hx : ∀ i j, |g x i j|≤Q)
    (hclose : ∀ i j,|g x i j-g 0 i j|≤D*r^2)
    (hfirst : ∀ a i j,|actualFirstSpatialMetricJet g x a i j|≤D*r)
    (hsecond : ∀ a b i j,|actualSecondSpatialMetricJet g x a b i j|≤B) :
    |actualSmoothCoordinateCurvatureDensity g x-backgroundLinearizedDensity g x|≤
      localActualDensityErrorConstant Q D B γ*r^2 := by
  have E := actual_local_metric_density_remainder g x Q D B γ r hQ hD hB hγ hr gS
    (center.symm ▸ centerMargin) marginSmall h₀ hx hclose hfirst hsecond
  have c (i j : Fin 4) : g 0 i j=backgroundGram i j := congrFun (congrFun center i) j
  simpa only [backgroundLinearizedDensity,localActualDensityErrorConstant,c,center,
    actual_background_coordinate_inverse,coordinateVolumeDensity,invariantVolumeFactor] using E

theorem actual_weighted_chart_density_error_in_physical_coordinates
    (g g' : ComponentField) (Ψ : Coord→Coord) (A : Set Coord)
    (meas : MeasurableSet A) (inj : InjOn Ψ A) (img : MeasurableSet (Ψ '' A))
    (geom : ∀ x∈A,ActualDensityChartOverlap g g' Ψ x)
    (φ : Coord→ℝ) (C r J : ℝ) (hC : 0≤C)
    (hJ : ∀ x∈A, |(fderiv ℝ Ψ x).det|≤J)
    (herr : ∀ y∈Ψ '' A,|actualSmoothCoordinateCurvatureDensity g' y-backgroundLinearizedDensity g' y|≤C*r^2)
    (hg : IntegrableOn (fun y=>φ y*actualSmoothCoordinateCurvatureDensity g' y) (Ψ '' A))
    (hlin : IntegrableOn (fun y=>φ y*backgroundLinearizedDensity g' y) (Ψ '' A))
    (hφ : IntegrableOn φ (Ψ '' A))
    (hs : IntegrableOn (fun x=>φ (Ψ x)) A)
    (hjint : IntegrableOn (fun x=>|(fderiv ℝ Ψ x).det| * |φ (Ψ x)|) A) :
    |(∫ x in A,φ (Ψ x)*actualSmoothCoordinateCurvatureDensity g x)-
      (∫ y in Ψ '' A,φ y*backgroundLinearizedDensity g' y)|≤
      (C*r^2*J)*(∫ x in A,|φ (Ψ x)|) := by
  rw [original_actual_weighted_chart_curvature_integral g g' Ψ A meas inj geom φ,←integral_sub hg hlin]
  simp_rw [←mul_sub]
  have Q : IntegrableOn (fun y=>φ y*(actualSmoothCoordinateCurvatureDensity g' y-
      backgroundLinearizedDensity g' y)) (Ψ '' A) := by
    have q : (fun y=>φ y*(actualSmoothCoordinateCurvatureDensity g' y-backgroundLinearizedDensity g' y))=
        ((fun y=>φ y*actualSmoothCoordinateCurvatureDensity g' y)-
          (fun y=>φ y*backgroundLinearizedDensity g' y)) := by
      funext y
      exact mul_sub _ _ _
    rw [q]
    exact hg.sub hlin
  have e : ∀ᵐ y ∂((volume : Measure Coord).restrict (Ψ '' A)),
      |φ y*(actualSmoothCoordinateCurvatureDensity g' y-backgroundLinearizedDensity g' y)|≤C*r^2*|φ y| := by
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure Coord)) img] with y hy
    rw [abs_mul,mul_comm (C*r^2)]
    exact mul_le_mul_of_nonneg_left (herr y hy) (abs_nonneg _)
  have H : (∫ y in Ψ '' A,|φ y*(actualSmoothCoordinateCurvatureDensity g' y-
      backgroundLinearizedDensity g' y)|)≤C*r^2*(∫ y in Ψ '' A,|φ y|) := by
    rw [←integral_const_mul]
    exact integral_mono_ae Q.abs (hφ.abs.const_mul _) e
  have D (x : Coord) (hx : x∈A) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) A x :=
    (((geom x hx).smoothΨ.differentiableAt (by decide)).hasFDerivAt).hasFDerivWithinAt
  have EI : (∫ y in Ψ '' A,|φ y|)=∫ x in A,|(fderiv ℝ Ψ x).det| * |φ (Ψ x)| := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume meas D inj]
    rfl
  have E2 : (∫ y in Ψ '' A,|φ y|)≤J*(∫ x in A,|φ (Ψ x)|) := by
    rw [EI,←integral_const_mul]
    refine integral_mono_ae hjint (hs.abs.const_mul J) ?_
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure Coord)) meas] with x hx
    exact mul_le_mul_of_nonneg_right (hJ x hx) (abs_nonneg _)
  exact (abs_integral_le_integral_abs.trans H).trans
    ((mul_le_mul_of_nonneg_left E2 (mul_nonneg hC (sq_nonneg r))).trans_eq (by ring))

#print axioms actual_background_coordinate_inverse
#print axioms actual_local_density_error_exact_cochain_center
#print axioms actual_weighted_chart_density_error_in_physical_coordinates
end
end SAQG.Sections.Gravity.ReggeInterpolation
