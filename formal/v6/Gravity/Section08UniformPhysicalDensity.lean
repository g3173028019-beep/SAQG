import Gravity.Section08NormalDensityGuard
import Gravity.ReggeUniformNormalMetricChart
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The §8.5 pointwise comparison on the actual compact family of
Koszul normal charts; the required second metric jet bound follows
from joint C² regularity. The weighted comparison uses the same
original frozen scalar pairing, not assumed continuum convergence. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar GeodesicBVP
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1600000

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H}

def PhysicalGeodesicHistory.actualNormalComponents (G : PhysicalGeodesicHistory R)
    (a : NormalChartParameters) : ComponentField :=
  fun x i j=>G.quadraticPullbackEval a.1 a.2 x (axis i) (axis j)

private theorem continuous_slice_spatial_derivative {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P×Coord→ℝ) (e : Coord) (hf : ContDiff ℝ 1 F) :
    Continuous (fun q : P×Coord=>derivativeIn e (fun x=>F (q.1,x)) q.2) := by
  have X (q : P×Coord) : derivativeIn e (fun x=>F (q.1,x)) q.2=fderiv ℝ F q (0,e) := by
    have H := (hf.differentiable (by norm_num) q).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 q.2)
    unfold derivativeIn
    change fderiv ℝ (F ∘ Prod.mk q.1) q.2 e=_
    rw [H.fderiv]
    rfl
  simp_rw [X]
  exact (hf.fderiv_right (by norm_num : (0:ℕ∞ω)+1≤1)).continuous.clm_apply continuous_const

private theorem contDiff_spatial_derivative_one {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : P×Coord→ℝ) (e : Coord) (hf : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun q : P×Coord=>derivativeIn e (fun x=>F (q.1,x)) q.2) := by
  have X (q : P×Coord) : derivativeIn e (fun x=>F (q.1,x)) q.2=fderiv ℝ F q (0,e) := by
    have H := (hf.differentiable (by norm_num) q).hasFDerivAt.comp q.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 q.2)
    unfold derivativeIn
    change fderiv ℝ (F ∘ Prod.mk q.1) q.2 e=_
    rw [H.fderiv]
    rfl
  simp_rw [X]
  exact (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).clm_apply contDiff_const

theorem PhysicalGeodesicHistory.actualNormalSecondJet_continuous
    (G : PhysicalGeodesicHistory R) (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ)
    (a b i j : Fin 4) :
    Continuous (fun q : NormalChartFamily=>actualSecondSpatialMetricJet
      (G.actualNormalComponents q.1) q.2 a b i j) := by
  let F := fun q : NormalChartFamily=>G.actualNormalComponents q.1 q.2 i j
  have HF : ContDiff ℝ 2 F := G.quadraticPullback_joint_component_C2 (axis i) (axis j) hg hΓ
  let V := fun q : NormalChartFamily=>derivativeIn (axis b) (fun y=>F (q.1,y)) q.2
  have HV : ContDiff ℝ 1 V := contDiff_spatial_derivative_one F _ HF
  exact continuous_slice_spatial_derivative V _ HV

private theorem compact_finite_entry_abs_bound {ι P : Type*} [Fintype ι] [TopologicalSpace P]
    (K : Set P) (hK : IsCompact K) (F : ι→P→ℝ) (H : ∀ i,Continuous (F i)) :
    ∃ B≥0,∀ p∈K,∀ i,|F i p|≤B := by
  have e (i : ι) : ∃ b≥0,∀ p∈K,|F i p|≤b := by
    obtain ⟨z,hz⟩ := (hK.image ((H i).norm)).bddAbove
    exact ⟨max 0 z,le_max_left _ _,fun p hp=>((hz ⟨p,hp,(Real.norm_eq_abs _).symm⟩)).trans (le_max_right _ _)⟩
  choose M hM HM using e
  refine ⟨∑ i,M i,Finset.sum_nonneg (fun i _=>hM i),fun p hp i=>?_⟩
  exact (HM i p hp).trans (Finset.single_le_sum (fun i _=>hM i) (Finset.mem_univ i))

theorem PhysicalGeodesicHistory.actualNormal_uniform_density_to_flat
    (G : PhysicalGeodesicHistory R) (K : Set NormalChartParameters) (hK : IsCompact K)
    (hg : ContDiff ℝ 2 G.g) (hΓ : ContDiff ℝ 2 G.Γ) (γ : ℝ) (hγ : 0<γ)
    (margin : ∀ p∈K,2*γ≤ -Matrix.det (G.actualNormalComponents p 0 : Matrix4)) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ p ∈ K, ∀ r : ℝ, 0 ≤ r → r ≤ δ → ∀ x : Coord, ‖x‖ ≤ r →
      let g := G.actualNormalComponents p
      |actualSmoothCoordinateCurvatureDensity g x -
        coordinateVolumeDensity (g 0)*classicalFlatScalar (coordinateMetricInverse (g 0))
          (fun q i j=>g q i j-g 0 i j) x| ≤ B*r^2 := by
  obtain ⟨D,hD,C⟩ := G.quadraticPullback_uniform_compact_parameters K hK hg hΓ
  have center (a : NormalChartParameters) i j :
      G.actualNormalComponents a 0 i j=G.g a (axis i) (axis j) := by
    exact congrArg (fun M : EdgeMetric Coord => M (axis i) (axis j))
      (G.quadraticPullback_center_metric a.1 a.2)
  have M0 (i : Fin 4×Fin 4) :
      Continuous (fun a : NormalChartParameters=>G.actualNormalComponents a 0 i.1 i.2) :=
    (G.quadraticPullback_joint_component_C2 _ _ hg hΓ).continuous.comp
      (continuous_id.prodMk continuous_const)
  obtain ⟨M,hM,HM⟩ := compact_finite_entry_abs_bound K hK _ M0
  obtain ⟨B,hB,HB⟩ := compact_finite_entry_abs_bound
    (K ×ˢ Metric.closedBall (0:Coord) 1) (hK.prod (isCompact_closedBall _ _))
    (fun t : FourCoordinateIndices=>fun q : NormalChartFamily=>actualSecondSpatialMetricJet
      (G.actualNormalComponents q.1) q.2 t.1 t.2.1 t.2.2.1 t.2.2.2)
    (fun t=>G.actualNormalSecondJet_continuous hg hΓ _ _ _ _)
  let Q₀ := 1+M+D
  have hQ₀ : 1≤Q₀ := by unfold Q₀; linarith
  let Γ₀ := 96*Q₀^3*D
  have hΓ₀ : 0≤Γ₀ := by unfold Γ₀; positivity
  let δ := min 1 (γ/(Γ₀+1))
  have δP : 0<δ := lt_min (by norm_num) (div_pos hγ (by positivity))
  let K₀ := 96*Q₀^4/γ
  let V₀ := Real.sqrt (96*Q₀^4)
  let I₀ := 16*K₀^2*D
  let W₀ := 96*Q₀^3*D/(2*Real.sqrt γ)
  let C₀ := 16*(V₀*K₀*(1920*K₀^2*D^2)+V₀*K₀*(48*I₀*B)+V₀*I₀*(48*K₀*B)+W₀*K₀*(48*K₀*B))
  refine ⟨δ,C₀,δP,by unfold C₀ V₀ K₀ I₀ W₀; positivity,?_⟩
  intro p hp r hr hrδ x hx
  have hr1 : r≤1 := hrδ.trans (min_le_left _ _)
  have hBall : x∈Metric.closedBall (0:Coord) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans hr1
  have hrΓ : Γ₀*r^2≤γ := by
    have hd : r≤γ/(Γ₀+1) := hrδ.trans (min_le_right _ _)
    have HW : r*(Γ₀+1)≤γ := (le_div_iff₀ (by positivity)).mp hd
    have hsq : r^2≤r := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1)]
    exact (mul_le_mul_of_nonneg_left hsq hΓ₀).trans (by nlinarith only [HW,hr])
  let g := G.actualNormalComponents p
  have hnear (i j : Fin 4) : |g x i j-g 0 i j|≤D*r^2 := by
    have Q := (C p hp x hBall i j).1
    change |g x i j-G.g p (axis i) (axis j)|≤_ at Q
    rw [←center p i j] at Q
    exact Q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) hD)
  have g0 (i j : Fin 4) : |g 0 i j|≤Q₀ :=
    (HM p hp (i,j)).trans (by unfold Q₀; linarith)
  have g1 (i j : Fin 4) : |g x i j|≤Q₀ := by
    have E := abs_add_le (g x i j-g 0 i j) (g 0 i j)
    rw [sub_add_cancel] at E
    have Z := add_le_add (hnear i j) (HM p hp (i,j))
    have Q := pow_le_pow_left₀ hr hr1 2
    exact E.trans (Z.trans (by unfold Q₀; nlinarith only [mul_le_mul_of_nonneg_left Q hD]))
  have hgS (q : Coord) (i j : Fin 4) : g q i j=g q j i := by
    unfold g PhysicalGeodesicHistory.actualNormalComponents PhysicalGeodesicHistory.quadraticPullbackEval
    exact G.metric_symm _ _ _
  have haxis (a : Fin 4) : ‖axis a‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : 0≤(1:ℝ))).2
    intro j
    by_cases E : a=j <;> simp [axis,E]
  have first (a i j : Fin 4) : |actualFirstSpatialMetricJet g x a i j|≤D*r := by
    have Q := (C p hp x hBall i j).2
    let F := fderiv ℝ (fun y=>g y i j) x
    change ‖F‖≤D*‖x‖ at Q
    have Z := (F.le_opNorm (axis a)).trans
      (mul_le_mul_of_nonneg_right Q (norm_nonneg _))
    change |F (axis a)|≤_
    rw [← Real.norm_eq_abs]
    exact Z.trans ((mul_le_mul_of_nonneg_left (haxis a) (by positivity)).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hx hD))
  have second (d e i j : Fin 4) : |actualSecondSpatialMetricJet g x d e i j|≤B :=
    HB (p,x) ⟨hp,hBall⟩ (d,e,i,j)
  exact actual_local_metric_density_remainder g x Q₀ D B γ r hQ₀ hD hB hγ hr
    hgS (margin p hp) hrΓ g0 g1 hnear first second

/-- A genuine compactly supported tested scalar rather than a point
curvature quotient. The uniform local density comparison gives the
actual chart integral bound with the test's L¹ mass, no double
differentiation of an unknown interpolation remainder. -/
theorem actual_weighted_local_density_error
    (C r : ℝ) (_hC : 0≤C) (f f₀ φ : Coord→ℝ)
    (hf : Integrable (fun x=>φ x*f x)) (hf₀ : Integrable (fun x=>φ x*f₀ x))
    (hφ : Integrable φ)
    (H : ∀ x,φ x≠0 → |f x-f₀ x|≤C*r^2) :
    |(∫ x,φ x*f x)-(∫ x,φ x*f₀ x)|≤(C*r^2)*(∫ x,|φ x|) := by
  rw [← integral_sub hf hf₀]
  have E : (fun x=>φ x*f x-φ x*f₀ x) = fun x=>φ x*(f x-f₀ x) := by
    funext x
    rw [mul_sub]
  rw [E]
  have h₁ : Integrable (fun x=>φ x*(f x-f₀ x)) := E ▸ hf.sub hf₀
  have P (x : Coord) : |φ x*(f x-f₀ x)|≤(C*r^2)*|φ x| := by
    by_cases hx : φ x=0
    · simp [hx]
    · rw [abs_mul,mul_comm (C*r^2)]
      exact mul_le_mul_of_nonneg_left (H x hx) (abs_nonneg _)
  have Cφ : Integrable (fun x=>(C*r^2)*|φ x|) := hφ.abs.const_mul _
  calc
    _ ≤ ∫ x,|φ x*(f x-f₀ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x,(C*r^2)*|φ x| := integral_mono h₁.abs Cφ P
    _ = _ := integral_const_mul ..

#print axioms PhysicalGeodesicHistory.actualNormalSecondJet_continuous
#print axioms PhysicalGeodesicHistory.actualNormal_uniform_density_to_flat
#print axioms actual_weighted_local_density_error
end
end SAQG.Sections.Gravity.ReggeInterpolation
