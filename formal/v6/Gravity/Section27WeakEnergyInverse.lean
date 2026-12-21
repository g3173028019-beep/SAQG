import Gravity.Section27Green
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

/-! A fixed-screen weak elliptic completion for the contrast equation
of 7549–7556. The graph is defined in actual scalar/gradient L²
spaces on the supplied area measure. The smooth trace core and its
Poincaré inequality remain inputs; neither elliptic regularity nor
smooth solvability of the manuscript screen is assumed or concluded. -/
namespace SAQG.Full.Gravity.ProductScreen.WeakEnergy

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- The genuine chart inverse metric yields a Euclidean two-component
energy trace by completing the square; no abstract positive matrix is
substituted for the chart form. -/
def chartEnergyTrace (a b c x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt a*(x+b/a*y),Real.sqrt ((a*c-b^2)/a)*y]

theorem actual_chart_energy_trace_norm_sq (a b c x y : ℝ) (ha : 0<a) (hdet : 0<a*c-b^2) :
    ‖chartEnergyTrace a b c x y‖^2=dirichletQuad a b c x y := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,
    exact_dirichlet_cofactor a b c x y ha.ne']
  change (Real.sqrt a*(x+b/a*y))^2+(Real.sqrt ((a*c-b^2)/a)*y)^2=_
  rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (div_nonneg hdet.le ha.le)]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

abbrev HeightL2 := Lp ℝ 2 μ
abbrev GradientL2 (n : ℕ) := Lp (EuclideanSpace ℝ (Fin n)) 2 μ
abbrev TracePair (n : ℕ) := WithLp 2 (HeightL2 μ × GradientL2 μ n)

variable [IsFiniteMeasure μ]

def ones : HeightL2 μ := Lp.const 2 μ (1:ℝ)

def areaMeanNumerator : HeightL2 μ →L[ℝ] ℝ := innerSL ℝ (ones μ)

theorem actual_area_mean_numerator (v : HeightL2 μ) :
    areaMeanNumerator μ v=∫ x,v x ∂μ := by
  change ⟪ones μ,v⟫_ℝ=_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p:=2) (μ:=μ) (c:=(1:ℝ))] with x hx
  change ⟪(ones μ) x,v x⟫_ℝ=v x
  change (ones μ) x=1 at hx
  rw [hx]
  simp

theorem actual_area_mean_of_ones : areaMeanNumerator μ (ones μ)=μ.real univ := by
  rw [actual_area_mean_numerator]
  have h := integral_congr_ae (Lp.coeFn_const (p:=2) (μ:=μ) (c:=(1:ℝ)))
  change (∫ x, (ones μ) x ∂μ)=(∫ _ : X, (1:ℝ) ∂μ) at h
  rw [h,integral_const,smul_eq_mul,mul_one]

/-- Constant subtraction with the actual area denominator. -/
def centeredSource (f : HeightL2 μ) : HeightL2 μ :=
  f-(areaMeanNumerator μ f/(μ.real univ)) • ones μ

theorem actual_centered_area_source_has_zero_mean (f : HeightL2 μ) (hμ : 0<μ.real univ) :
    (∫ x, (centeredSource μ f) x ∂μ)=0 := by
  rw [← actual_area_mean_numerator]
  unfold centeredSource
  rw [map_sub,map_smul,actual_area_mean_of_ones,smul_eq_mul,div_mul_cancel₀ _ hμ.ne',sub_self]

variable {n : ℕ}

/-- The smooth input is a scalar core contained in actual L². The
differential trace is a linear map into geometric energy components.
In an atlas those components can be assembled from `chartEnergyTrace`. -/
def traceGraph (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) :
    core →ₗ[ℝ] TracePair μ n :=
  (WithLp.linearEquiv 2 ℝ (HeightL2 μ × GradientL2 μ n)).symm.toLinearMap.comp
    (core.subtype.prod d)

def meanZeroTraces (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) :
    Submodule ℝ (TracePair μ n) :=
  (traceGraph μ core d).range ⊓
    ((areaMeanNumerator μ).comp (WithLp.fstL 2 ℝ (HeightL2 μ) (GradientL2 μ n))).ker

def completedMeanZero (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) :
    Submodule ℝ (TracePair μ n) := (meanZeroTraces μ core d).topologicalClosure

def potential (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) :
    completedMeanZero μ core d →L[ℝ] HeightL2 μ :=
  (WithLp.fstL 2 ℝ (HeightL2 μ) (GradientL2 μ n)).comp (completedMeanZero μ core d).subtypeL

def energyGradient (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) :
    completedMeanZero μ core d →L[ℝ] GradientL2 μ n :=
  (WithLp.sndL 2 ℝ (HeightL2 μ) (GradientL2 μ n)).comp (completedMeanZero μ core d).subtypeL

def SmoothCorePoincare (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) :
    Prop := ∃ C : ℝ, 0≤C ∧ ∀ z∈meanZeroTraces μ core d, ‖z.fst‖≤C*‖z.snd‖

theorem actual_completed_potential_zero_mean
    (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n)
    (z : completedMeanZero μ core d) : (∫ x, (potential μ core d z) x ∂μ)=0 := by
  let K := (areaMeanNumerator μ).comp (WithLp.fstL 2 ℝ (HeightL2 μ) (GradientL2 μ n))
  have hK : completedMeanZero μ core d≤K.ker :=
    Submodule.topologicalClosure_minimal (meanZeroTraces μ core d)
      (show meanZeroTraces μ core d≤K.ker from inf_le_right) K.isClosed_ker
  have hz : (z : TracePair μ n)∈K.ker := hK z.property
  rw [← actual_area_mean_numerator]
  exact hz

theorem actual_poincare_extends_to_energy_completion
    (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n)
    {C : ℝ} (hC : ∀ z∈meanZeroTraces μ core d, ‖z.fst‖≤C*‖z.snd‖)
    (z : completedMeanZero μ core d) : ‖potential μ core d z‖≤C*‖energyGradient μ core d z‖ := by
  let L := WithLp.fstL 2 ℝ (HeightL2 μ) (GradientL2 μ n)
  let R := WithLp.sndL 2 ℝ (HeightL2 μ) (GradientL2 μ n)
  have hcl : IsClosed {p : TracePair μ n | ‖L p‖≤C*‖R p‖} :=
    isClosed_le L.continuous.norm (continuous_const.mul R.continuous.norm)
  change (z : TracePair μ n)∈{p | ‖L p‖≤C*‖R p‖}
  have hsub : (meanZeroTraces μ core d : Set (TracePair μ n))⊆{p | ‖L p‖≤C*‖R p‖} :=
    fun p hp=>hC p hp
  exact closure_minimal hsub hcl z.property

private def dirichletBilinear (core : Submodule ℝ (HeightL2 μ))
    (d : core →ₗ[ℝ] GradientL2 μ n) (F : ℝ) :
    completedMeanZero μ core d →L[ℝ] completedMeanZero μ core d →L[ℝ] ℝ :=
  F • (innerSL ℝ).bilinearComp (energyGradient μ core d) (energyGradient μ core d)

private theorem dirichletBilinear_value
    (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n) (F : ℝ)
    (u v : completedMeanZero μ core d) :
    dirichletBilinear μ core d F u v=F*⟪energyGradient μ core d u,energyGradient μ core d v⟫_ℝ := rfl

private theorem actual_dirichlet_is_coercive
    (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n)
    (F : ℝ) (hF : 0<F) (hP : SmoothCorePoincare μ core d) :
    IsCoercive (dirichletBilinear μ core d F) := by
  obtain ⟨C,hC,hP⟩ := hP
  have hc : 0<C^2+1 := by positivity
  refine ⟨F/(C^2+1),div_pos hF hc,fun z=>?_⟩
  let g := energyGradient μ core d z
  let f := potential μ core d z
  have hp : ‖f‖≤C*‖g‖ := actual_poincare_extends_to_energy_completion μ core d hP z
  have hsq := pow_le_pow_left₀ (norm_nonneg f) hp 2
  have hn : ‖z‖^2=‖f‖^2+‖g‖^2 := WithLp.prod_norm_sq_eq_of_L2 (z : TracePair μ n)
  have hz : ‖z‖*‖z‖≤(C^2+1)*‖g‖^2 := by
    rw [← pow_two, hn]
    nlinarith only [hsq]
  calc
    F/(C^2+1)*‖z‖*‖z‖ = (F/(C^2+1))*(‖z‖*‖z‖) := by ring
    _ ≤ (F/(C^2+1))*((C^2+1)*‖g‖^2) := mul_le_mul_of_nonneg_left hz (div_pos hF hc).le
    _ = F*‖g‖^2 := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    _ = dirichletBilinear μ core d F z z := by
      rw [dirichletBilinear_value,real_inner_self_eq_norm_sq]

private theorem actual_weak_inverse_inner
    (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n)
    (F : ℝ) (hF : 0<F) (hP : SmoothCorePoincare μ core d) (f : HeightL2 μ) :
    ∃! z : completedMeanZero μ core d, ∀ v : completedMeanZero μ core d,
      F*⟪energyGradient μ core d z,energyGradient μ core d v⟫_ℝ=⟪f,potential μ core d v⟫_ℝ := by
  let E := completedMeanZero μ core d
  let _ : CompleteSpace E := (meanZeroTraces μ core d).isClosed_topologicalClosure.completeSpace_coe
  let ℓ : E →L[ℝ] ℝ := (innerSL ℝ f).comp (potential μ core d)
  let w := (InnerProductSpace.toDual ℝ E).symm ℓ
  let hB := actual_dirichlet_is_coercive μ core d F hF hP
  let z := hB.continuousLinearEquivOfBilin.symm w
  have hw (v : E) : ⟪w,v⟫_ℝ=⟪f,potential μ core d v⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  have H (v : E) : dirichletBilinear μ core d F z v=⟪w,v⟫_ℝ := by
    rw [← hB.continuousLinearEquivOfBilin_apply]
    exact congrArg (fun t : E=>⟪t,v⟫_ℝ) (hB.continuousLinearEquivOfBilin.apply_symm_apply w)
  refine ⟨z,fun v=>?_,fun q hq=>?_⟩
  · rw [← dirichletBilinear_value]
    exact (H v).trans (hw v)
  · have hy : w=hB.continuousLinearEquivOfBilin q := by
      apply hB.unique_continuousLinearEquivOfBilin
      intro v
      rw [dirichletBilinear_value,hq v]
      exact hw v
    apply hB.continuousLinearEquivOfBilin.injective
    rw [←hy]
    exact (hB.continuousLinearEquivOfBilin.apply_symm_apply w).symm

/-- Actual weak energy equation in the closed graph on the chosen
area measure. This is an existence-and-uniqueness conclusion, not
a hypothesis of the construction. No smoothness upgrade is asserted. -/
theorem original_mean_zero_weak_inverse_on_completed_energy
    (core : Submodule ℝ (HeightL2 μ)) (d : core →ₗ[ℝ] GradientL2 μ n)
    (F : ℝ) (hF : 0<F) (hP : SmoothCorePoincare μ core d) (f : HeightL2 μ) :
    ∃! z : completedMeanZero μ core d, ∀ v : completedMeanZero μ core d,
      F*(∫ x, ⟪(energyGradient μ core d z) x,(energyGradient μ core d v) x⟫_ℝ ∂μ)=
        ∫ x, f x*(potential μ core d v) x ∂μ := by
  have H (v : completedMeanZero μ core d) :
      ⟪f,potential μ core d v⟫_ℝ=(∫ x, f x*(potential μ core d v) x ∂μ) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  obtain ⟨z,hz,hu⟩ := actual_weak_inverse_inner μ core d F hF hP f
  refine ⟨z,fun v=>?_,fun q hq=>?_⟩
  · rw [← H v, ← MeasureTheory.L2.inner_def (energyGradient μ core d z) (energyGradient μ core d v)]
    exact hz v
  · apply hu q
    intro v
    rw [H v, MeasureTheory.L2.inner_def (energyGradient μ core d q) (energyGradient μ core d v)]
    exact hq v

#print axioms actual_chart_energy_trace_norm_sq
#print axioms actual_area_mean_numerator
#print axioms actual_centered_area_source_has_zero_mean
#print axioms actual_completed_potential_zero_mean
#print axioms actual_poincare_extends_to_energy_completion
#print axioms original_mean_zero_weak_inverse_on_completed_energy
end
end SAQG.Full.Gravity.ProductScreen.WeakEnergy
