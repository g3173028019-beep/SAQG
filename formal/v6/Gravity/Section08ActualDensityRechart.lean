import Gravity.Section08ActualDensityIdentity
import Mathlib.MeasureTheory.Function.Jacobian

/-! True tested coordinate Einstein density transport on a common
interior chart overlap. Every local input is a metric/Koszul/regularity
condition, never an assumed Riemann or density transformation.
The chart change acts on the actual Lebesgue measure. -/
open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.ReggeInterpolation
open AffineStar GeodesicBVP GeodesicEdge
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000

def edgeMetricAsBilin (g : EdgeMetric Coord) : Coord→ₗ[ℝ]Coord→ₗ[ℝ]ℝ :=
  LinearMap.mk₂ ℝ (fun v w=>g v w)
    (by intro u v w; rw [map_add]; rfl)
    (by intro r u w; rw [map_smul]; rfl)
    (by intro v u w; rw [map_add])
    (by intro r v w; rw [map_smul])

theorem coordinateMetric_congruence (G G' : Matrix4) (J : Coord→ₗ[ℝ]Coord)
    (H : ∀ v w,coordinateEdgeMetric G v w=coordinateEdgeMetric G' (J v) (J w)) :
    G=(coordinateTransitionMatrix J)ᵀ*G'*coordinateTransitionMatrix J := by
  have R (M : Matrix4) : coordinateBilinMatrix (edgeMetricAsBilin (coordinateEdgeMetric M))=M := by
    apply Matrix.ext
    intro i j
    exact coordinateEdgeMetric_basis M i j
  have S := coordinateBilinMatrix_chart (edgeMetricAsBilin (coordinateEdgeMetric G))
    (edgeMetricAsBilin (coordinateEdgeMetric G')) J H
  rwa [R,R] at S

theorem coordinateTransitionMatrix_exact_basis (J : Coord→ₗ[ℝ]Coord) :
    coordinateTransitionMatrix J=LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) J := by
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  change J (axis j) i=J (Pi.single j 1) i
  have E : axis j=Pi.single j 1 := by
    funext k
    by_cases H : k=j
    · subst k
      simp [axis]
    · simp [axis,H,Ne.symm H]
  rw [E]

theorem coordinateTransitionMatrix_unit (J : Coord≃ₗ[ℝ]Coord) :
    IsUnit (coordinateTransitionMatrix J.toLinearMap).det := by
  rw [coordinateTransitionMatrix_exact_basis]
  exact J.isUnit_det _ _

structure ActualDensityChartOverlap (g g' : ComponentField) (Ψ : Coord→Coord) (x : Coord) : Prop where
  smoothΨ : ContDiffAt ℝ 3 Ψ x
  smoothg : ∀ i j,ContDiffAt ℝ 2 (fun y=>g y i j) x
  smoothg' : ∀ i j,ContDiffAt ℝ 2 (fun y=>g' y i j) (Ψ x)
  symmetricg : ∀ y i j,g y i j=g y j i
  symmetricg' : ∀ y i j,g' y i j=g' y j i
  determinantg : ∀ᶠ y in 𝓝 x,(asCoordinateMatrix g y).det<0
  determinantg' : ∀ᶠ y in 𝓝 (Ψ x),(asCoordinateMatrix g' y).det<0
  derivativeIsEquiv : ∃ J : Coord≃ₗ[ℝ]Coord, ∀ v,J v=fderiv ℝ Ψ x v
  smoothConnection : DifferentiableAt ℝ (coordinateRaisedField g) x
  smoothConnection' : DifferentiableAt ℝ (coordinateRaisedField g') (Ψ x)
  nativeOverlap : ∀ᶠ z in 𝓝 x,
    let G := fun y=>coordinateEdgeMetric (g y)
    let G' := fun y=>coordinateEdgeMetric (g' y)
    ContDiffAt ℝ 2 Ψ z ∧ DifferentiableAt ℝ G z ∧ DifferentiableAt ℝ G' (Ψ z) ∧
    (∀ᶠ q in 𝓝 z,G q=chartPullbackEdgeMetric (fderiv ℝ Ψ q) (G' (Ψ q))) ∧
    (∀ u v,G' (Ψ z) u v=G' (Ψ z) v u) ∧ Function.Injective (G' (Ψ z)) ∧
    Function.Surjective (fderiv ℝ Ψ z) ∧ MetricKoszulAt G (coordinateRaisedField g) z ∧
    MetricKoszulAt G' (coordinateRaisedField g') (Ψ z)

theorem original_actual_smooth_curvature_density_rechart
    (g g' : ComponentField) (Ψ : Coord→Coord) (x : Coord)
    (S : ActualDensityChartOverlap g g' Ψ x) :
    actualSmoothCoordinateCurvatureDensity g x=
      abs (fderiv ℝ Ψ x).det*actualSmoothCoordinateCurvatureDensity g' (Ψ x) := by
  obtain ⟨J,Jlaw⟩ := S.derivativeIsEquiv
  let M := coordinateTransitionMatrix J.toLinearMap
  let G := asCoordinateMatrix g x
  let G' := asCoordinateMatrix g' (Ψ x)
  let Γ := coordinateRaisedField g
  let Γ' := coordinateRaisedField g'
  have K (a b c : Coord) : J (coordinateRiemann Γ x a b c)=
      coordinateRiemann Γ' (Ψ x) (J a) (J b) (J c) := by
    simp only [Jlaw]
    exact actual_koszul_Riemann_chart_covariance (fun y=>coordinateEdgeMetric (g y))
      (fun y=>coordinateEdgeMetric (g' y)) Γ Γ' Ψ x S.smoothΨ
      S.smoothConnection S.smoothConnection' S.nativeOverlap a b c
  have eRic := actual_Ricci_component_trace_chart Γ Γ' x (Ψ x) J K
  have eG : G=Mᵀ*G'*M := by
    apply coordinateMetric_congruence
    intro u v
    have h := S.nativeOverlap.self_of_nhds.2.2.2.1.self_of_nhds
    change coordinateEdgeMetric (g x)=chartPullbackEdgeMetric (fderiv ℝ Ψ x)
       (coordinateEdgeMetric (g' (Ψ x))) at h
    rw [h,chartPullbackEdgeMetric_apply]
    change coordinateEdgeMetric G' (fderiv ℝ Ψ x u) (fderiv ℝ Ψ x v)=
      coordinateEdgeMetric G' (J u) (J v)
    rw [Jlaw,Jlaw]
  have Jmat : M.det=(fderiv ℝ Ψ x).det := by
    have j : J.toLinearMap=(fderiv ℝ Ψ x).toLinearMap := LinearMap.ext Jlaw
    unfold M
    rw [coordinateTransitionMatrix_exact_basis,j,LinearMap.det_toMatrix]
  let R := (coordinateBilinMatrix (actualTraceRicci Γ x))ᵀ
  let R' := (coordinateBilinMatrix (actualTraceRicci Γ' (Ψ x)))ᵀ
  have eR : R=Mᵀ*R'*M := by
    unfold R R'
    rw [eRic,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,mul_assoc]
  have N := S.determinantg.self_of_nhds
  have N' := S.determinantg'.self_of_nhds
  have V := original_coordinate_volume_Jacobian G G' M eG N'
  have C := original_coordinate_scalar_contraction_invariant G G' R R' M
    (isUnit_iff_ne_zero.mpr N.ne) (isUnit_iff_ne_zero.mpr N'.ne)
    (coordinateTransitionMatrix_unit J) eG eR
  rw [original_actual_density_equals_ricci_trace_contraction g x S.smoothg S.symmetricg
      (S.determinantg.mono (fun _ h=>h.ne)) S.smoothConnection,
    original_actual_density_equals_ricci_trace_contraction g' (Ψ x) S.smoothg' S.symmetricg'
      (S.determinantg'.mono (fun _ h=>h.ne)) S.smoothConnection']
  change coordinateVolumeDensity G*coordinateInvariantScalar G R=
    abs (fderiv ℝ Ψ x).det*(coordinateVolumeDensity G'*coordinateInvariantScalar G' R')
  rw [V,C,Jmat,mul_assoc]

theorem original_actual_weighted_chart_curvature_integral
    (g g' : ComponentField) (Ψ : Coord→Coord) (A : Set Coord)
    (meas : MeasurableSet A) (inj : InjOn Ψ A)
    (geom : ∀ x∈A,ActualDensityChartOverlap g g' Ψ x) (f : Coord→ℝ) :
    (∫ x in A,(f (Ψ x))*actualSmoothCoordinateCurvatureDensity g x)=
      (∫ y in Ψ '' A,f y*actualSmoothCoordinateCurvatureDensity g' y) := by
  have J (x : Coord) (hx : x∈A) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) A x :=
    (((geom x hx).smoothΨ.differentiableAt (by decide)).hasFDerivAt).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume meas J inj]
  apply setIntegral_congr_fun meas
  intro x hx
  change f (Ψ x)*actualSmoothCoordinateCurvatureDensity g x=
    abs (fderiv ℝ Ψ x).det * (f (Ψ x)*actualSmoothCoordinateCurvatureDensity g' (Ψ x))
  rw [original_actual_smooth_curvature_density_rechart g g' Ψ x (geom x hx)]
  ring

#print axioms original_actual_smooth_curvature_density_rechart
#print axioms original_actual_weighted_chart_curvature_integral
end
end SAQG.Sections.Gravity.ReggeInterpolation
