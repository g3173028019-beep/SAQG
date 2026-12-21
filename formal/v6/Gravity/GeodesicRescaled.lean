import Gravity.GeodesicSuperposition
import Gravity.Remainder

/-! Short-edge geodesic in scale-free coordinates. This construction performs
the scaling *before* solving the boundary-value problem, so the normalized
signed energy has an actual value at zero scale, not a quotient there. -/
namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter MeasureTheory GeodesicBVP GeodesicParamJet
open scoped Topology ContDiff Interval
set_option linter.unusedSectionVars false
noncomputable section

variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform geometric controls over the chosen parameter tube. `R` is a
velocity-ball radius in normalized coordinates; it is not the normal-chart
radius used in the action remainder of the manuscript. -/
structure UniformChart (P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  scale : P → ℝ
  origin : P → E
  direction : P → E
  Γ : P × E → Connection E
  g : P × E → EdgeMetric E
  Γ_cont : ∀ p, Continuous (fun x => Γ (p,x))
  A : ℝ
  R : ℝ
  b : ℝ
  K : ℝ
  L : ℝ
  A_nonneg : 0 ≤ A
  R_nonneg : 0 ≤ R
  b_nonneg : 0 ≤ b
  K_nonneg : 0 ≤ K
  L_nonneg : 0 ≤ L
  direction_bound : ∀ p, ‖direction p‖ ≤ A
  scale_bound : ∀ p, |scale p| ≤ b
  coefficient_bound : ∀ p x, ‖x-origin p‖ ≤ |scale p| *(A+R) → ‖Γ (p,x)‖ ≤ K
  coefficient_lip : ∀ p x y,
    ‖x-origin p‖ ≤ |scale p| *(A+R) → ‖y-origin p‖ ≤ |scale p| *(A+R) →
    ‖Γ (p,x)-Γ (p,y)‖ ≤ L*‖x-y‖
  strictly_into_ball : 2*(b*K)*(A+R)^2 < R
  contract : 2*((b^2*L)*(A+R)^2+2*(b*K)*(A+R)) < 1

def UniformChart.place (U : UniformChart P E) (p : P) (ξ : E) : E :=
  U.origin p+U.scale p • ξ

def UniformChart.scaledΓ (U : UniformChart P E) (z : P × E) : Connection E :=
  U.scale z.1 • U.Γ (z.1, U.place z.1 z.2)

def UniformChart.scaledMetric (U : UniformChart P E) (z : P × E) : EdgeMetric E :=
  U.g (z.1, U.place z.1 z.2)

theorem UniformChart.place_bound (U : UniformChart P E) (p : P) {ξ : E}
    (hξ : ‖ξ‖ ≤ U.A+U.R) : ‖U.place p ξ-U.origin p‖ ≤ |U.scale p| *(U.A+U.R) := by
  unfold UniformChart.place
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hξ (abs_nonneg _)

theorem connection_norm_smul (s : ℝ) (B : Connection E) :
    ‖s • B‖ = ‖s‖*‖B‖ := by
  let := NormedSpace.toNormSMulClass (𝕜:=ℝ) (E:=Connection E)
  exact norm_smul s B

theorem UniformChart.scaledΓ_bound (U : UniformChart P E) (p : P) {ξ : E}
    (hξ : ‖ξ‖ ≤ U.A+U.R) : ‖U.scaledΓ (p,ξ)‖ ≤ U.b*U.K := by
  unfold UniformChart.scaledΓ
  rw [connection_norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (U.scale_bound _) (U.coefficient_bound _ _ (U.place_bound p hξ))
    (norm_nonneg (U.Γ (p,U.place p ξ))) U.b_nonneg

theorem UniformChart.scaledΓ_lip (U : UniformChart P E) (p : P) {ξ ζ : E}
    (hξ : ‖ξ‖ ≤ U.A+U.R) (hζ : ‖ζ‖ ≤ U.A+U.R) :
    ‖U.scaledΓ (p,ξ)-U.scaledΓ (p,ζ)‖ ≤ (U.b^2*U.L)*‖ξ-ζ‖ := by
  unfold UniformChart.scaledΓ
  simp only
  let A := U.Γ (p, U.place p ξ)
  let B := U.Γ (p, U.place p ζ)
  have hs : U.scale p • A - U.scale p • B = U.scale p • (A-B) := by
    ext u v
    change U.scale p • (A u v) - U.scale p • (B u v) = U.scale p • (A u v-B u v)
    exact (smul_sub _ _ _).symm
  change ‖U.scale p • A - U.scale p • B‖≤_
  rw [hs, connection_norm_smul, Real.norm_eq_abs]
  have hxy : U.place p ξ-U.place p ζ = U.scale p • (ξ-ζ) := by
    rw [UniformChart.place,UniformChart.place,smul_sub]
    abel
  calc
    _ ≤ |U.scale p| *(U.L*‖U.place p ξ-U.place p ζ‖) :=
      mul_le_mul_of_nonneg_left
        (U.coefficient_lip _ _ _ (U.place_bound p hξ) (U.place_bound p hζ)) (abs_nonneg _)
    _ = (|U.scale p|^2*U.L)*‖ξ-ζ‖ := by
      rw [hxy, norm_smul, Real.norm_eq_abs]
      ring
    _ ≤ _ := by
      have hh : |U.scale p|^2 ≤ U.b^2 := by
        gcongr
        exact U.scale_bound p
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hh U.L_nonneg) (norm_nonneg _)

/-- The same strict velocity ball is valid at every scale, including zero. -/
def UniformChart.tube (U : UniformChart P E) (p : P) : EdgeTube E where
  start := 0
  e := U.direction p
  Γ := fun ξ => U.scaledΓ (p,ξ)
  cΓ := by
    have hp : Continuous (U.place p) := by
      unfold UniformChart.place
      exact continuous_const.add (continuous_id.const_smul (U.scale p))
    have hpΓ : Continuous (fun ξ : E => U.Γ (p,U.place p ξ)) := (U.Γ_cont p).comp hp
    change Continuous (U.scale p • fun ξ : E => U.Γ (p,U.place p ξ))
    exact hpΓ.const_smul (U.scale p)
  a := U.A
  r := U.R
  K := U.b*U.K
  L := U.b^2*U.L
  a_nonneg := U.A_nonneg
  r_nonneg := U.R_nonneg
  K_nonneg := mul_nonneg U.b_nonneg U.K_nonneg
  L_nonneg := mul_nonneg (sq_nonneg _) U.L_nonneg
  edge_bound := U.direction_bound p
  gamma_bound := fun _ h => U.scaledΓ_bound p (by simpa using h)
  gamma_lipschitz := fun _ _ h k => U.scaledΓ_lip p (by simpa using h) (by simpa using k)
  maps_ball := U.strictly_into_ball.le
  contraction := U.contract

theorem UniformChart.fixed_inside (U : UniformChart P E) (p : P) :
    ‖((U.tube p).fixed : PathFn E)‖ < U.R := by
  let D := U.tube p
  change ‖(D.fixed : PathFn E)‖ < U.R
  rw [←D.fixed_eq]
  exact ((greenMap_bound _).trans (mul_le_mul_of_nonneg_left
    (D.force_bound _ ((D.ball_iff _).mp D.fixed.property)) (by norm_num))).trans_lt
    (by dsimp [D, UniformChart.tube]; convert U.strictly_into_ball using 1; ring)

def UniformChart.normalizedEnergy (U : UniformChart P E) : P → ℝ :=
  chartSignedEnergy U.tube U.scaledMetric

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem UniformChart.scaledΓ_contDiff (U : UniformChart P E) (n : ℕ∞ω)
    (hs : ContDiff ℝ n U.scale) (ho : ContDiff ℝ n U.origin)
    (hΓ : ContDiff ℝ n U.Γ) : ContDiff ℝ n U.scaledΓ := by
  let := NormedSpace.toIsBoundedSMul (𝕜:=ℝ) (E:=Connection E)
  unfold UniformChart.scaledΓ UniformChart.place
  exact (hs.comp contDiff_fst).smul (hΓ.comp (contDiff_fst.prodMk
    ((ho.comp contDiff_fst).add ((hs.comp contDiff_fst).smul contDiff_snd))))

theorem UniformChart.scaledMetric_contDiff (U : UniformChart P E) (n : ℕ∞ω)
    (hs : ContDiff ℝ n U.scale) (ho : ContDiff ℝ n U.origin)
    (hg : ContDiff ℝ n U.g) : ContDiff ℝ n U.scaledMetric := by
  unfold UniformChart.scaledMetric UniformChart.place
  exact hg.comp (contDiff_fst.prodMk
    ((ho.comp contDiff_fst).add ((hs.comp contDiff_fst).smul contDiff_snd)))

theorem UniformChart.fixed_C3 (U : UniformChart P E)
    (hs : ContDiff ℝ 3 U.scale) (ho : ContDiff ℝ 3 U.origin)
    (he : ContDiff ℝ 3 U.direction) (hΓ : ContDiff ℝ 3 U.Γ) :
    ContDiff ℝ 3 (fun p => ((U.tube p).fixed : PathFn E)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let k := 2*((U.b^2*U.L)*(U.A+U.R)^2+2*(U.b*U.K)*(U.A+U.R))
  have hk : 0≤k := by
    unfold k
    positivity [U.A_nonneg, U.R_nonneg, U.b_nonneg, U.K_nonneg, U.L_nonneg]
  exact smooth_tube_fixed_C3 U.tube U.scaledΓ p U.R k hk U.contract (U.fixed_inside p)
    (.of_forall fun _ => rfl) (.of_forall fun _ => le_rfl)
    contDiffAt_const he.contDiffAt (U.scaledΓ_contDiff 3 hs ho hΓ) (fun _ _ => rfl)

theorem UniformChart.normalizedEnergy_C3 (U : UniformChart P E)
    (hs : ContDiff ℝ 3 U.scale) (ho : ContDiff ℝ 3 U.origin)
    (he : ContDiff ℝ 3 U.direction) (hΓ : ContDiff ℝ 3 U.Γ) (hg : ContDiff ℝ 3 U.g) :
    ContDiff ℝ 3 U.normalizedEnergy := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact chartSignedEnergy_contDiffAt U.tube U.scaledMetric 3 p
    (U.scaledMetric_contDiff 3 hs ho hg)
    contDiffAt_const he.contDiffAt (U.fixed_C3 hs ho he hΓ).contDiffAt

/-- Uniform operator-norm bounds for the first three normalized energy jets on
a compact set of joint scale/shape/metric controls; the compact set may include
points of zero scale. No division by the scale is used here. -/
theorem UniformChart.uniform_normalized_jets (U : UniformChart P E)
    (hs : ContDiff ℝ 3 U.scale) (ho : ContDiff ℝ 3 U.origin)
    (he : ContDiff ℝ 3 U.direction) (hΓ : ContDiff ℝ 3 U.Γ) (hg : ContDiff ℝ 3 U.g)
    {S : Set P} (hS : IsCompact S) (j : ℕ) (hj : j ≤ 3) :
    ∃ M : ℝ, ∀ p ∈ S, ‖iteratedFDeriv ℝ j U.normalizedEnergy p‖ ≤ M := by
  have h : Continuous (iteratedFDeriv ℝ j U.normalizedEnergy) :=
    (U.normalizedEnergy_C3 hs ho he hΓ hg).continuous_iteratedFDeriv (by exact_mod_cast hj)
  obtain ⟨M, hM⟩ := hS.bddAbove_image h.norm.continuousOn
  exact ⟨M, fun p hp => hM (mem_image_of_mem _ hp)⟩

end
end SAQG.Sections.Gravity.GeodesicRescaled

namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter MeasureTheory GeodesicBVP GeodesicParamJet
open scoped Topology ContDiff Interval
set_option linter.unusedSectionVars false
noncomputable section
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def UniformChart.physicalCurve (U : UniformChart P E) (p : P) (t : ℝ) : E :=
  U.place p (straight 0 (U.direction p) t+(U.tube p).deviation t)

def UniformChart.physicalVelocity (U : UniformChart P E) (p : P) (t : ℝ) : E :=
  U.scale p • (U.direction p+(U.tube p).deviationVel t)

def UniformChart.physicalEnergy (U : UniformChart P E) (p : P) : ℝ :=
  edgeEnergy (fun x => U.g (p,x)) (U.physicalCurve p) (U.physicalVelocity p)

theorem UniformChart.physicalCurve_deriv (U : UniformChart P E) (p : P) (t : UnitParam) :
    HasDerivAt (U.physicalCurve p) (U.physicalVelocity p t) t := by
  exact (((straight_deriv 0 (U.direction p) t).add ((U.tube p).solves.deriv t)).const_smul
    (U.scale p)).const_add (U.origin p)

theorem UniformChart.physicalCurve_ends (U : UniformChart P E) (p : P) :
    U.physicalCurve p 0 = U.origin p ∧
      U.physicalCurve p 1 = U.origin p+U.scale p • U.direction p := by
  unfold UniformChart.physicalCurve UniformChart.place straight
  simp [(U.tube p).solves.ends.1, (U.tube p).solves.ends.2]

private theorem bilinear_scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : E →L[ℝ] E →L[ℝ] V) (s : ℝ) (v : E) :
    B (s • v) (s • v) = s^2 • (B v v) := by
  rw [B.map_smul]
  change s • (B v (s • v)) = _
  rw [(B v).map_smul,smul_smul,pow_two]

theorem UniformChart.physicalVelocity_deriv (U : UniformChart P E) (p : P) (t : UnitParam) :
    HasDerivAt (U.physicalVelocity p)
      (-(U.Γ (p, U.physicalCurve p t)) (U.physicalVelocity p t) (U.physicalVelocity p t)) t := by
  have H := (((U.tube p).solves.acceleration t).const_add (U.direction p)).const_smul (U.scale p)
  let B := U.Γ (p, U.physicalCurve p t)
  let v := U.direction p + (U.tube p).deviationVel t
  let s := U.scale p
  have H' : HasDerivAt (U.physicalVelocity p) (s • (-(s • (B v v)))) t := H
  change HasDerivAt (U.physicalVelocity p) (-(B (s • v) (s • v))) t
  rw [bilinear_scale, ←smul_neg, pow_two, ←smul_smul, smul_neg]
  exact H'

/-- Physical squared energy is exactly scale squared times the extended
normalized energy on the same affinely parametrized branch. -/
theorem UniformChart.physicalEnergy_eq_scaled (U : UniformChart P E) (p : P) :
    U.physicalEnergy p = (U.scale p)^2 * U.normalizedEnergy p := by
  unfold UniformChart.physicalEnergy UniformChart.normalizedEnergy chartSignedEnergy edgeEnergy
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  let B := U.g (p, U.physicalCurve p t)
  let v := U.direction p + (U.tube p).deviationVel t
  let s := U.scale p
  change B (s • v) (s • v) = s^2*B v v
  exact bilinear_scale B s v

theorem UniformChart.normalizedEnergy_eq_quotient (U : UniformChart P E) (p : P)
    (hs : U.scale p ≠ 0) : U.normalizedEnergy p = U.physicalEnergy p/(U.scale p)^2 := by
  rw [U.physicalEnergy_eq_scaled p, mul_comm]
  exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hs)).symm

theorem UniformChart.zero_branch (U : UniformChart P E) (p : P) (hs : U.scale p = 0)
    (t : UnitParam) : (U.tube p).deviation t=0 ∧ (U.tube p).deviationVel t=0 := by
  let D := U.tube p
  have h0 : ∀ x, D.Γ x=0 := by
    intro x
    change U.scale p • U.Γ (p,U.place p x) = 0
    rw [hs]
    ext u v
    change (0:ℝ) • (U.Γ (p,U.place p x) u v) = (0:E)
    exact zero_smul ℝ _
  have hh : D.Solves (fun _ => 0) (fun _ => 0) := by
    refine ⟨continuous_const, continuous_const, ⟨rfl,rfl⟩, fun s => hasDerivAt_const (s:ℝ) (0:E),
      ?_, fun _ => by simpa [D, UniformChart.tube] using U.R_nonneg⟩
    intro s
    rw [h0]
    simpa using hasDerivAt_const (s:ℝ) (0:E)
  exact ⟨(D.unique hh t).1.symm, (D.unique hh t).2.symm⟩

/-- Zero scale has the exact constant-metric straight value. This is an equality
for the extended branch, rather than assigning a limit to a singular quotient. -/
theorem UniformChart.normalizedEnergy_zero (U : UniformChart P E) (p : P) (hs : U.scale p = 0) :
    U.normalizedEnergy p = U.g (p, U.origin p) (U.direction p) (U.direction p) := by
  unfold UniformChart.normalizedEnergy chartSignedEnergy edgeEnergy
  rw [← show (∫ t in (0:ℝ)..1, U.g (p, U.origin p) (U.direction p) (U.direction p)) =
    U.g (p, U.origin p) (U.direction p) (U.direction p) by simp]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
  have hz := U.zero_branch p hs ⟨t,ht⟩
  dsimp only
  rw [UniformChart.scaledMetric,UniformChart.place,hs,zero_smul,add_zero,hz.2,add_zero]
  rfl

end
end SAQG.Sections.Gravity.GeodesicRescaled
