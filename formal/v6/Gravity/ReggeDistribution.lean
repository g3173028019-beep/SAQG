import Gravity.ReggeInterpolation
import Gravity.PartitionJump
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Bulk weak consistency of the actual Regge interpolant, proved by
moving both flat linearized scalar derivatives onto compact smooth tests.
Collar registration is an exact identity for each fixed mesh, separate from
and not a surrogate for the convergence theorem. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter AffineStar GeodesicEdge MeasureTheory Topology SAQG.Gravity
open scoped BigOperators ContDiff
noncomputable section

def selectedInterpolation (cell : ℕ → Coord → AffineCell) (g : Coord → EdgeMetric Coord)
    (n : ℕ) (x u v : Coord) : ℝ :=
  interpolant (cell n x) g u v

theorem component_test_convergence (cell : ℕ → Coord → AffineCell)
    (g : Coord → EdgeMetric Coord) (D : Set Coord) (L C : ℝ)
    (hL : 0≤L) (hC : 0≤C) (hg : Continuous g)
    (sym : ∀ x u v, g x u v=g x v u) (lip : metricLipschitzOn g D L)
    (h : ℕ → ℝ) (hzero : Tendsto h atTop (𝓝 0)) (_hNonneg : ∀ n, 0≤h n)
    (u v : Coord) (ψ : Coord → ℝ) (hψ : Integrable ψ)
    (hMeas : ∀ n, AEStronglyMeasurable (fun x => selectedInterpolation cell g n x u v*ψ x) volume)
    (hW : Integrable (fun x => g x u v*ψ x))
    (hGeometry : ∀ n x, ψ x≠0 →
      let S := cell n x
      x∈Metric.closedBall S.base S.h ∧ Metric.closedBall S.base S.h ⊆ D ∧
        S.h≤h n ∧ ‖(S.frame.symm : Coord →L[ℝ] Coord)‖≤C) :
    Tendsto (fun n => ∫ x, selectedInterpolation cell g n x u v*ψ x)
      atTop (𝓝 (∫ x, g x u v*ψ x)) := by
  let K : ℝ := 48*L*C^2*‖u‖*‖v‖
  have hK : 0≤K := by dsimp [K]; positivity
  let e := fun n x => selectedInterpolation cell g n x u v*ψ x-g x u v*ψ x
  have hE (n : ℕ) (x : Coord) : ‖e n x‖ ≤ (K*h n)*‖ψ x‖ := by
    by_cases hx : ψ x=0
    · simp [e,hx]
    · obtain ⟨hxD,hBall,hh,hS⟩ := hGeometry n x hx
      have hb := interpolant_pointwise_error (cell n x) g D L C hL hC hS lip hg sym hBall x hxD u v
      have he : ‖selectedInterpolation cell g n x u v-g x u v‖≤K*h n := by
        rw [Real.norm_eq_abs]
        unfold selectedInterpolation
        calc
          _ ≤ 48*L*C^2*(cell n x).h*‖u‖*‖v‖ := hb
          _ = K*(cell n x).h := by unfold K; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hh hK
      unfold e
      rw [←sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hG (n : ℕ) : Integrable (fun x => (K*h n)*‖ψ x‖) := hψ.norm.const_mul _
  have hInt (n : ℕ) : Integrable (e n) := (hG n).mono'
    ((hMeas n).sub hW.aestronglyMeasurable) (Eventually.of_forall (hE n))
  have hInt' (n : ℕ) : Integrable (fun x => selectedInterpolation cell g n x u v*ψ x) := by
    have he : (fun x => selectedInterpolation cell g n x u v*ψ x)=
        fun x => e n x+g x u v*ψ x := by funext x; unfold e; ring
    rw [he]
    exact (hInt n).add hW
  have hErr (n : ℕ) :
      ‖(∫ x, selectedInterpolation cell g n x u v*ψ x)-(∫ x, g x u v*ψ x)‖≤
        (K*h n)*(∫ x, ‖ψ x‖) := by
    rw [←integral_sub (hInt' n) hW]
    change ‖∫ x, e n x‖≤_
    calc
      _ ≤ ∫ x, ‖e n x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (K*h n)*‖ψ x‖ := integral_mono (hInt n).norm (hG n) (hE n)
      _ = _ := integral_const_mul _ _
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero (fun _ => norm_nonneg _) hErr (by
    simpa using (tendsto_const_nhds.mul hzero).mul
      (tendsto_const_nhds (x:=∫ x, ‖ψ x‖)))

def derivativeIn (u : Coord) (f : Coord → ℝ) (x : Coord) : ℝ :=
  fderiv ℝ f x u

theorem directional_contDiff_one {f : Coord → ℝ} (hf : ContDiff ℝ 2 f) (u : Coord) :
    ContDiff ℝ 1 (derivativeIn u f) :=
  (hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

theorem derivativeIn_compact {f : Coord → ℝ} (hf : HasCompactSupport f) (u : Coord) :
    HasCompactSupport (derivativeIn u f) :=
  hf.fderiv_apply ℝ u

private theorem directional_integration_by_parts (f ψ : Coord → ℝ) (v : Coord)
    (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    (∫ x, f x*derivativeIn v ψ x) = -(∫ x, derivativeIn v f x*ψ x) := by
  have hF : Continuous (derivativeIn v f) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hP : Continuous (derivativeIn v ψ) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hF.mul hψ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc))
    ((hf.continuous.mul hP).integrable_of_hasCompactSupport (HasCompactSupport.mul_left (derivativeIn_compact hc v)))
    ((hf.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc))
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hψ.differentiable (by norm_num) x)

theorem directional_double_transfer (f ψ : Coord → ℝ) (u v : Coord)
    (hf : ContDiff ℝ 2 f) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    (∫ x, f x*derivativeIn v (derivativeIn u ψ) x) =
      ∫ x, derivativeIn u (derivativeIn v f) x*ψ x := by
  have h₁ := directional_integration_by_parts f (derivativeIn u ψ) v
    (hf.of_le (by norm_num)) (directional_contDiff_one hψ u) (derivativeIn_compact hc u)
  have h₂ := directional_integration_by_parts (derivativeIn v f) ψ u
    (directional_contDiff_one hf v) (hψ.of_le (by norm_num)) hc
  rw [h₁,h₂,neg_neg]

abbrev ComponentField := Coord → Fin 4 → Fin 4 → ℝ

def weight (η : Fin 4 → Fin 4 → ℝ) (a b i j : Fin 4) : ℝ :=
  η a i*η b j-η a b*η i j

def weakFlatScalar (η : Fin 4 → Fin 4 → ℝ) (k : ComponentField) (φ : Coord → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    weight η a b i j * ∫ x, k x i j*derivativeIn (axis b) (derivativeIn (axis a) φ) x

def classicalFlatScalar (η : Fin 4 → Fin 4 → ℝ) (k : ComponentField) (x : Coord) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    weight η a b i j*derivativeIn (axis a) (derivativeIn (axis b) (fun y => k y i j)) x

/-- With constant inverse background components η, this is the usual
linear curvature contraction (raised double divergence minus trace
Laplacian). Both derivatives transfer analytically onto the actual smooth
compactly supported scalar test, without any regularity of the interpolant. -/
theorem weakFlatScalar_eq_smooth_integral (η : Fin 4 → Fin 4 → ℝ) (k : ComponentField)
    (φ : Coord → ℝ) (hk : ∀ i j, ContDiff ℝ 2 (fun x => k x i j))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    weakFlatScalar η k φ = ∫ x, classicalFlatScalar η k x*φ x := by
  have hInt (a b i j : Fin 4) : Integrable (fun x =>
      (weight η a b i j*derivativeIn (axis a) (derivativeIn (axis b) (fun y => k y i j)) x)*φ x) := by
    have hD : Continuous (derivativeIn (axis a) (derivativeIn (axis b) (fun y => k y i j))) :=
      ((directional_contDiff_one (hk i j) (axis b)).continuous_fderiv (by norm_num)).clm_apply
        continuous_const
    exact ((continuous_const.mul hD).mul hφ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hc)
  unfold weakFlatScalar classicalFlatScalar
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt a b i j))))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hInt a b i j)))]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt a b i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hInt a b i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_double_transfer _ φ (axis a) (axis b) (hk i j) hφ hc]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

structure TestedRefinement (cell : ℕ → Coord → AffineCell)
    (D : Set Coord) (φ : Coord → ℝ) (C : ℝ) where
  h : ℕ → ℝ
  toZero : Tendsto h atTop (𝓝 0)
  nonneg : ∀ n, 0≤h n
  geometry : ∀ n x, x∈tsupport φ →
    let S := cell n x
    x∈convexHull ℝ (range S.vertex) ∧ Metric.closedBall S.base S.h ⊆ D ∧
      S.h≤h n ∧ ‖(S.frame.symm : Coord →L[ℝ] Coord)‖≤C

theorem bulk_weak_interpolation (η : Fin 4 → Fin 4 → ℝ)
    (cell : ℕ → Coord → AffineCell) (g : Coord → EdgeMetric Coord) (D : Set Coord) (φ : Coord → ℝ)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (hg : Continuous g) (hgc : ∀ i j : Fin 4, ContDiff ℝ 2 (fun x => g x (axis i) (axis j)))
    (sym : ∀ x u v, g x u v=g x v u)
    (lip : metricLipschitzOn g D L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (Q : TestedRefinement cell D φ C)
    (hMeas : ∀ n i j, Measurable (fun x => selectedInterpolation cell g n x (axis i) (axis j))) :
    Tendsto (fun n => weakFlatScalar η (fun x i j => selectedInterpolation cell g n x (axis i) (axis j)) φ)
      atTop (𝓝 (∫ x, classicalFlatScalar η (fun y i j => g y (axis i) (axis j)) x*φ x)) := by
  rw [←weakFlatScalar_eq_smooth_integral η (fun y i j => g y (axis i) (axis j)) φ hgc hφ hc]
  have each (a b i j : Fin 4) :
      Tendsto (fun n => ∫ x, selectedInterpolation cell g n x (axis i) (axis j)*
        derivativeIn (axis b) (derivativeIn (axis a) φ) x) atTop
        (𝓝 (∫ x, g x (axis i) (axis j)*derivativeIn (axis b) (derivativeIn (axis a) φ) x)) := by
    let ψ := derivativeIn (axis b) (derivativeIn (axis a) φ)
    have hψc : Continuous ψ :=
      ((directional_contDiff_one hφ (axis a)).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hψs : HasCompactSupport ψ := derivativeIn_compact (derivativeIn_compact hc (axis a)) (axis b)
    apply component_test_convergence cell g D L C hL hC hg sym lip Q.h Q.toZero Q.nonneg
      (axis i) (axis j) ψ (hψc.integrable_of_hasCompactSupport hψs)
    · intro n
      exact ((hMeas n i j).mul hψc.measurable).aestronglyMeasurable
    · exact ((hgc i j).continuous.mul hψc).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hψs)
    · intro n x hx
      have hm : x∈tsupport φ :=
        (tsupport_fderiv_apply_subset ℝ (f:=φ) (axis a))
          ((tsupport_fderiv_apply_subset ℝ (f:=derivativeIn (axis a) φ) (axis b))
            (subset_tsupport ψ hx))
      obtain ⟨hxC,hD,hh,hS⟩ := Q.geometry n x hm
      exact ⟨(cell n x).simplex_subset_ball hxC,hD,hh,hS⟩
  unfold weakFlatScalar
  exact tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
    tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
      tendsto_const_nhds.mul (each a b i j)))))

/-- Exact registration bridge. The per-mesh identity is the only remaining
geometric input to this adapter; the limit itself is now derived, not supplied. -/
theorem registered_bulk_weak_from_interpolation {U T H X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (A : ℕ → PartitionedStar U T H X Y) (η : Fin 4 → Fin 4 → ℝ)
    (cell : ℕ → Coord → AffineCell) (g : Coord → EdgeMetric Coord) (D : Set Coord) (φ : Coord → ℝ)
    (L C : ℝ) (hL : 0≤L) (hC : 0≤C)
    (hg : Continuous g) (hgc : ∀ i j : Fin 4, ContDiff ℝ 2 (fun x => g x (axis i) (axis j)))
    (sym : ∀ x u v, g x u v=g x v u)
    (lip : metricLipschitzOn g D L)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (Q : TestedRefinement cell D φ C)
    (hMeas : ∀ n i j, Measurable (fun x => selectedInterpolation cell g n x (axis i) (axis j)))
    (collar_identity : ∀ n,
      tot (A n).charts (fun p => tot ((A n).patch p).facets ((A n).patch p).curvatureFacet) =
        weakFlatScalar η (fun x i j => selectedInterpolation cell g n x (axis i) (axis j)) φ) :
    converges (fun n => tot (A n).hinges (A n).flatTerm)
      (∫ x, classicalFlatScalar η (fun y i j => g y (axis i) (axis j)) x*φ x) := by
  apply partitioned_flat_weak
  simp_rw [collar_identity]
  exact bulk_weak_interpolation η cell g D φ L C hL hC hg hgc sym lip hφ hc Q hMeas

end
end SAQG.Sections.Gravity.ReggeInterpolation
