import Foundation.WessZuminoDuffyTransgression
import Foundation.WessZuminoDuffyMeasure

/-! Exact comparison of the actual SU(3) Cartan integral in Duffy
coordinates with its ordinary positively oriented affine simplex
integral, using the genuine triangular Jacobian and pullback.
The orientation is the explicitly chosen (x₀,x₁,x₂) chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem cartan_smul_real_left (s : ℝ) (A B C : Mat3) :
    cartan (s • A) B C = s • cartan A B C := by
  simp [cartan,Matrix.trace_smul]

theorem cartan_smul_real_mid (s : ℝ) (A B C : Mat3) :
    cartan A (s • B) C = s • cartan A B C := by
  rw [cartan_cycle A (s • B) C,cartan_smul_real_left,cartan_cycle A B C]

theorem cartan_smul_real_right (s : ℝ) (A B C : Mat3) :
    cartan A B (s • C) = s • cartan A B C := by
  rw [← cartan_cycle (s • C) A B,cartan_smul_real_left,cartan_cycle C A B]

theorem cartan_add_mid (A B B' C : Mat3) :
    cartan A (B+B') C = cartan A B C + cartan A B' C := by
  rw [cartan_cycle A (B+B') C,cartan_add_left,← cartan_cycle A B C,← cartan_cycle A B' C]

theorem cartan_dup_right (A B : Mat3) : cartan A B B = 0 := by simp [cartan,comm]

theorem cartan_dup_outer (A B : Mat3) : cartan A B A = 0 := by
  rw [cartan_cycle,cartan_dup_right]

theorem cartan_dup_left (A B : Mat3) : cartan A A B = 0 := by
  rw [cartan_cycle,cartan_dup_outer]

theorem cartan_triangular_wz (A B C : Mat3) (a b d e g : ℝ) :
    cartan (A+a • B+b • C) (d • B+e • C) (g • C) = (d*g) • cartan A B C := by
  simp only [cartan_smul_real_right,cartan_add_mid,cartan_smul_real_mid,cartan_add_left,
    cartan_smul_real_left,cartan_dup_right,cartan_dup_outer,cartan_dup_left,
    smul_zero,add_zero,smul_smul]
  rw [mul_comm g d]

theorem wzBarycentric3_contDiff : ContDiff ℝ 2 su3Barycentric3 := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun x : Real3 => x i) :=
    (ContinuousLinearMap.proj i : Real3 →L[ℝ] ℝ).contDiff
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact contDiff_const.sub (((h 0).add (h 1)).add (h 2))

noncomputable def wzOrdinarySimplexChart (U : SmoothSU3 WZBarycentricChart) : SmoothSU3 VariationChart :=
  pullbackSmoothSU3 U (fun x => (x.1,su3Barycentric3 x.2))
    (contDiff_fst.prodMk (wzBarycentric3_contDiff.comp contDiff_snd))

def wzDuffyCartesianParam (x : VariationChart) : VariationChart :=
  (x.1,wzDuffyCartesian x.2)

theorem wzDuffyCartesianParam_contDiff : ContDiff ℝ 2 wzDuffyCartesianParam := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun x : Real3 => x i) :=
    (ContinuousLinearMap.proj i : Real3 →L[ℝ] ℝ).contDiff
  have hc : ContDiff ℝ 2 wzDuffyCartesian := by
    apply contDiff_pi.2
    intro i
    fin_cases i
    · exact h 0
    · exact (contDiff_const.sub (h 0)).mul (h 1)
    · exact ((contDiff_const.sub (h 0)).mul (contDiff_const.sub (h 1))).mul (h 2)
  exact contDiff_fst.prodMk (hc.comp contDiff_snd)

theorem wzDuffyCube_eq_pullback (U : SmoothSU3 WZBarycentricChart) :
    wzDuffyCube U = pullbackSmoothSU3 (wzOrdinarySimplexChart U) wzDuffyCartesianParam
      wzDuffyCartesianParam_contDiff := by
  apply smoothSU3_eq_of_field
  funext x
  change U.field (x.1,wzDuffy3 x.2) =
    U.field (x.1,su3Barycentric3 (wzDuffyCartesian x.2))
  rw [wzDuffyCartesian_reweights]

theorem wzDuffyCartesianParam_derivative_basis (x : VariationChart) (i : Fin 3) :
    fderiv ℝ wzDuffyCartesianParam x (liftBasis i) =
      (0,wzDuffyJacobianCLM x.2 (spaceBasis i)) := by
  let A : VariationChart →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Real3
  let B : VariationChart →L[ℝ] Real3 := ContinuousLinearMap.snd ℝ ℝ Real3
  have hb := (wzDuffyCartesian_hasFDerivAt x.2).comp x B.hasFDerivAt
  have h : HasFDerivAt wzDuffyCartesianParam (A.prod ((wzDuffyJacobianCLM x.2).comp B)) x :=
    A.hasFDerivAt.prodMk hb
  rw [h.fderiv]
  rfl

theorem wzDuffyJacobian_columns (x : Real3) :
    wzDuffyJacobianCLM x (spaceBasis 0) =
      spaceBasis 0+(-x 1) • spaceBasis 1+ (-(1-x 1)*x 2) • spaceBasis 2 ∧
    wzDuffyJacobianCLM x (spaceBasis 1) =
      (1-x 0) • spaceBasis 1 + (-(1-x 0)*x 2) • spaceBasis 2 ∧
    wzDuffyJacobianCLM x (spaceBasis 2) = ((1-x 0)*(1-x 1)) • spaceBasis 2 := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    simp [wzDuffyJacobianCLM,spaceBasis,ContinuousLinearMap.pi_apply]

theorem wzCurrent_tangent_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : SmoothSU3 E) (x a b : E) : current U x (a+b) = current U x a+current U x b := by
  simp [current,dM,mul_add]

theorem wzCurrent_tangent_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : SmoothSU3 E) (x a : E) (s : ℝ) : current U x (s • a) = s • current U x a := by
  simp [current,dM]

theorem wzDuffyCube_density_eq (U : SmoothSU3 WZBarycentricChart) (r : ℝ) (x : Real3) :
    chartCube (wzDuffyCube U) (r,x) =
      ((1-x 0)^2*(1-x 1)) • chartCube (wzOrdinarySimplexChart U) (r,wzDuffyCartesian x) := by
  let G := wzOrdinarySimplexChart U
  let q : VariationChart := (r,wzDuffyCartesian x)
  rw [wzDuffyCube_eq_pullback]
  simp only [chartCube,cubeDensity,pullbackSmoothSU3_current,wzDuffyCartesianParam_derivative_basis,
    traceWedgeCube_eq]
  obtain ⟨h0,h1,h2⟩ := wzDuffyJacobian_columns x
  change 3 * cartan (current G q (0,wzDuffyJacobianCLM x (spaceBasis 0)))
    (current G q (0,wzDuffyJacobianCLM x (spaceBasis 1)))
    (current G q (0,wzDuffyJacobianCLM x (spaceBasis 2))) =
      ((1-x 0)^2*(1-x 1)) •
        (3 * cartan (current G q (liftBasis 0)) (current G q (liftBasis 1)) (current G q (liftBasis 2)))
  rw [h0,h1,h2]
  have e0 : ((0,spaceBasis 0+(-x 1) • spaceBasis 1+(-(1-x 1)*x 2) • spaceBasis 2) :
      VariationChart) =
      liftBasis 0+(-x 1) • liftBasis 1+(-(1-x 1)*x 2) • liftBasis 2 := by
    apply Prod.ext
    · simp [liftBasis]
    · rfl
  have e1 : ((0,(1-x 0) • spaceBasis 1+(-(1-x 0)*x 2) • spaceBasis 2) :
      VariationChart) = (1-x 0) • liftBasis 1+(-(1-x 0)*x 2) • liftBasis 2 := by
    apply Prod.ext
    · simp [liftBasis]
    · rfl
  have e2 : ((0,((1-x 0)*(1-x 1)) • spaceBasis 2) : VariationChart) =
      ((1-x 0)*(1-x 1)) • liftBasis 2 := by
    apply Prod.ext
    · simp [liftBasis]
    · rfl
  rw [e0,e1,e2]
  simp only [wzCurrent_tangent_add,wzCurrent_tangent_smul,cartan_triangular_wz]
  have hc : (1-x 0)*((1-x 0)*(1-x 1)) = (1-x 0)^2*(1-x 1) := by ring
  rw [hc]
  simp only [Complex.real_smul]
  ring

noncomputable def wzOrdinarySimplexIntegral (U : SmoothSU3 WZBarycentricChart) (r : ℝ) : ℂ :=
  ∫ x in wzClosedSimplex3, chartCube (wzOrdinarySimplexChart U) (r,x)

theorem wzDuffyCube_integral_eq_ordinary (U : SmoothSU3 WZBarycentricChart) (r : ℝ) :
    boxWZ (wzDuffyCube U) 0 1 r = wzOrdinarySimplexIntegral U r := by
  unfold boxWZ wzOrdinarySimplexIntegral
  rw [wzDuffy_integral_changeVariables]
  simp_rw [wzDuffyCube_density_eq]

end SAQG.Foundation.WessZumino
