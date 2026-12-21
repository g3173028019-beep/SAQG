import Gravity.Section27ActualTraceCoefficients
import Gravity.Section27AtlasGradientTrace

/-! One actual Fréchet covector trace on the shared scalar core, in the
existing weak-energy L² codomain. The only supplied atlas data are
finitely many compact restrictions of the genuine native charts and
their coverage; all scalar gradients, inverse coefficients, weights,
integrability and linearity are derived. Independence from the chosen
cover requires the actual mixed overlap identifications separately. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace SAQG.Full.Gravity.ProductScreen

local instance linearCovectorMeasurable : MeasurableSpace FourCoreScreen := borel FourCoreScreen
local instance linearCovectorBorel : BorelSpace FourCoreScreen := ⟨rfl⟩

variable {I : Type*} [Fintype I]

def actualCovectorWeight (A : I→ActualCovectorPatch) (i : I) : FourCoreScreen→ℝ :=
  AtlasTrace.coverWeight (fun j=>(A j).region) i

def actualCovectorP (A : I→ActualCovectorPatch) (u : actualSmoothHeightL2Core)
    (i : I) : FourCoreScreen→ℝ := actualRestrictedCovector (A i) u capE₀

def actualCovectorQ (A : I→ActualCovectorPatch) (u : actualSmoothHeightL2Core)
    (i : I) : FourCoreScreen→ℝ := actualRestrictedCovector (A i) u capE₁

def actualCovectorAtlasEnergy (A : I→ActualCovectorPatch) (u : actualSmoothHeightL2Core) :
    FourCoreScreen→ℝ :=
  AtlasTrace.atlasEnergy (actualCovectorWeight A) (actualTraceA ∘ A) (actualTraceB ∘ A)
    (actualTraceC ∘ A) (actualCovectorP A u) (actualCovectorQ A u)

def actualCovectorAtlasFunction (A : I→ActualCovectorPatch) (u : actualSmoothHeightL2Core) :
    FourCoreScreen→EuclideanSpace ℝ (Fin (Fintype.card I*2)) :=
  AtlasTrace.patchGradient (actualCovectorWeight A) (actualTraceA ∘ A) (actualTraceB ∘ A)
    (actualTraceC ∘ A) (actualCovectorP A u) (actualCovectorQ A u)

private theorem actualWeightMeasurable (A : I→ActualCovectorPatch) (i : I) :
    Measurable (actualCovectorWeight A i) :=
  AtlasTrace.coverWeight_measurable _ (fun j=>(A j).openRegion.measurableSet) i

private theorem actualWeightNonnegative (A : I→ActualCovectorPatch) (i : I) (x : FourCoreScreen) :
    0≤actualCovectorWeight A i x :=
  AtlasTrace.coverWeight_nonneg _ i x

private theorem actualWeightBounded (A : I→ActualCovectorPatch)
    (hA : ∀ x,∃ i,x∈(A i).region) (i : I) (x : FourCoreScreen) :
    actualCovectorWeight A i x≤1 := by
  classical
  rw [←AtlasTrace.coverWeight_sum (fun j=>(A j).region) hA x]
  exact Finset.single_le_sum (fun j _=>actualWeightNonnegative A j x) (Finset.mem_univ i)

private theorem actualMetricPositiveOfWeight (A : I→ActualCovectorPatch)
    (hA : ∀ x,∃ i,x∈(A i).region) (i : I) (x : FourCoreScreen)
    (h : 0<actualCovectorWeight A i x) :
    0<actualTraceA (A i) x ∧ 0<actualTraceA (A i) x*actualTraceC (A i) x-(actualTraceB (A i) x)^2 :=
  actual_trace_coefficients_positive (A i) ((AtlasTrace.coverWeight_pos_iff _ hA i x).mp h)

theorem actual_covector_atlas_function_measurable (A : I→ActualCovectorPatch)
    (u : actualSmoothHeightL2Core) : Measurable (actualCovectorAtlasFunction A u) :=
  AtlasTrace.patch_gradient_measurable _ _ _ _ _ _ (actualWeightMeasurable A)
    (fun i=>(actual_trace_coefficients_measurable (A i)).1)
    (fun i=>(actual_trace_coefficients_measurable (A i)).2.1)
    (fun i=>(actual_trace_coefficients_measurable (A i)).2.2)
    (fun i=>actual_restricted_covector_measurable (A i) u capE₀)
    (fun i=>actual_restricted_covector_measurable (A i) u capE₁)

theorem actual_covector_atlas_energy_integrable (A : I→ActualCovectorPatch)
    (hA : ∀ x,∃ i,x∈(A i).region) (u : actualSmoothHeightL2Core) :
    Integrable (actualCovectorAtlasEnergy A u) actualFourCoreQuietArea := by
  unfold actualCovectorAtlasEnergy AtlasTrace.atlasEnergy
  apply integrable_finsetSum
  intro i _
  obtain ⟨ma,mb,mc⟩ := actual_trace_coefficients_measurable (A i)
  obtain ⟨⟨Ca,hCa,ba⟩,⟨Cb,hCb,bb⟩,⟨Cc,hCc,bc⟩⟩ := actual_trace_coefficients_bounded (A i)
  obtain ⟨Cp,hCp,bp⟩ := actual_restricted_covector_bounded (A i) u capE₀
  obtain ⟨Cq,hCq,bq⟩ := actual_restricted_covector_bounded (A i) u capE₁
  have mp := actual_restricted_covector_measurable (A i) u capE₀
  have mq := actual_restricted_covector_measurable (A i) u capE₁
  have hM := (actualWeightMeasurable A i).mul
    (((ma.mul (mp.pow_const 2)).add (((measurable_const (a := (2:ℝ))).mul mb |>.mul mp).mul mq)).add
      (mc.mul (mq.pow_const 2)))
  refine Integrable.of_bound hM.aestronglyMeasurable
    (Ca*Cp^2+2*Cb*Cp*Cq+Cc*Cq^2) (ae_of_all _ fun x=>?_ )
  let w := actualCovectorWeight A i x
  let a := actualTraceA (A i) x
  let b := actualTraceB (A i) x
  let c := actualTraceC (A i) x
  let p := actualCovectorP A u i x
  let q := actualCovectorQ A u i x
  change abs (w*dirichletQuad a b c p q)≤_
  have ha : (abs a)≤Ca := ba x
  have hb : (abs b)≤Cb := bb x
  have hc : (abs c)≤Cc := bc x
  have hp : (abs p)≤Cp := bp x
  have hq : (abs q)≤Cq := bq x
  have hw : (abs w)≤1 := by rw [abs_of_nonneg (actualWeightNonnegative A i x)]; exact actualWeightBounded A hA i x
  rw [abs_mul]
  calc
    (abs w)*abs (dirichletQuad a b c p q) ≤ 1*abs (dirichletQuad a b c p q) :=
      mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ Ca*Cp^2+2*Cb*Cp*Cq+Cc*Cq^2 := by
      rw [one_mul,dirichletQuad]
      have H := (abs_add_le (a*p^2+2*b*p*q) (c*q^2)).trans
        (add_le_add (abs_add_le (a*p^2) (2*b*p*q)) le_rfl)
      apply H.trans
      simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      gcongr

omit [Fintype I] in
private theorem actualCovectorP_add (A : I→ActualCovectorPatch) (u v : actualSmoothHeightL2Core) :
    actualCovectorP A (u+v)=actualCovectorP A u+actualCovectorP A v := by
  funext i
  exact actual_restricted_covector_add (A i) u v capE₀

omit [Fintype I] in
private theorem actualCovectorQ_add (A : I→ActualCovectorPatch) (u v : actualSmoothHeightL2Core) :
    actualCovectorQ A (u+v)=actualCovectorQ A u+actualCovectorQ A v := by
  funext i
  exact actual_restricted_covector_add (A i) u v capE₁

omit [Fintype I] in
private theorem actualCovectorP_smul (A : I→ActualCovectorPatch) (r : ℝ)
    (u : actualSmoothHeightL2Core) :
    actualCovectorP A (r • u)=r • actualCovectorP A u := by
  funext i
  exact actual_restricted_covector_smul (A i) r u capE₀

omit [Fintype I] in
private theorem actualCovectorQ_smul (A : I→ActualCovectorPatch) (r : ℝ)
    (u : actualSmoothHeightL2Core) :
    actualCovectorQ A (r • u)=r • actualCovectorQ A u := by
  funext i
  exact actual_restricted_covector_smul (A i) r u capE₁

private theorem weightedEnergyComponent_add (w a b c p q r s : ℝ) (k : Fin 2) :
    Real.sqrt w*WeakEnergy.chartEnergyTrace a b c (p+r) (q+s) k=
      Real.sqrt w*WeakEnergy.chartEnergyTrace a b c p q k+
        Real.sqrt w*WeakEnergy.chartEnergyTrace a b c r s k := by
  fin_cases k <;> simp [WeakEnergy.chartEnergyTrace] <;> ring

private theorem weightedEnergyComponent_smul (w a b c p q r : ℝ) (k : Fin 2) :
    Real.sqrt w*WeakEnergy.chartEnergyTrace a b c (r*p) (r*q) k=
      r*(Real.sqrt w*WeakEnergy.chartEnergyTrace a b c p q k) := by
  fin_cases k <;> simp [WeakEnergy.chartEnergyTrace] <;> ring

theorem actual_covector_atlas_function_add (A : I→ActualCovectorPatch)
    (u v : actualSmoothHeightL2Core) (x : FourCoreScreen) :
    actualCovectorAtlasFunction A (u+v) x=
      actualCovectorAtlasFunction A u x+actualCovectorAtlasFunction A v x := by
  unfold actualCovectorAtlasFunction
  rw [actualCovectorP_add,actualCovectorQ_add]
  ext k
  exact weightedEnergyComponent_add _ _ _ _ _ _ _ _ _

theorem actual_covector_atlas_function_smul (A : I→ActualCovectorPatch)
    (r : ℝ) (u : actualSmoothHeightL2Core) (x : FourCoreScreen) :
    actualCovectorAtlasFunction A (r • u) x=r • actualCovectorAtlasFunction A u x := by
  unfold actualCovectorAtlasFunction
  rw [actualCovectorP_smul,actualCovectorQ_smul]
  ext k
  exact weightedEnergyComponent_smul _ _ _ _ _ _ _ _

theorem actual_covector_atlas_function_memLp (A : I→ActualCovectorPatch)
    (hA : ∀ x,∃ i,x∈(A i).region) (u : actualSmoothHeightL2Core) :
    MemLp (actualCovectorAtlasFunction A u) 2 actualFourCoreQuietArea :=
  AtlasTrace.patch_gradient_memLp _ _ _ _ _ _ _ (actual_covector_atlas_function_measurable A u)
    (actualWeightNonnegative A) (actualMetricPositiveOfWeight A hA)
    (actual_covector_atlas_energy_integrable A hA u)

/-- The one shared trace, into the existing completed-energy gradient
space, with an actual finite compact native cover as geometry input. -/
def actualLinearCovectorTrace (A : I→ActualCovectorPatch) (hA : ∀ x,∃ i,x∈(A i).region) :
    actualSmoothHeightL2Core →ₗ[ℝ]
      WeakEnergy.GradientL2 actualFourCoreQuietArea (Fintype.card I*2) where
  toFun u := (actual_covector_atlas_function_memLp A hA u).toLp _
  map_add' u v := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MemLp.coeFn_toLp (actual_covector_atlas_function_memLp A hA (u+v)),
      MemLp.coeFn_toLp (actual_covector_atlas_function_memLp A hA u),
      MemLp.coeFn_toLp (actual_covector_atlas_function_memLp A hA v),
      MeasureTheory.Lp.coeFn_add ((actual_covector_atlas_function_memLp A hA u).toLp _)
        ((actual_covector_atlas_function_memLp A hA v).toLp _)] with x h h₁ h₂ h₃
    exact h.trans ((actual_covector_atlas_function_add A u v x).trans
      (h₃.trans (congrArg₂ (·+·) h₁ h₂)).symm)
  map_smul' r u := by
    apply MeasureTheory.Lp.ext
    filter_upwards [MemLp.coeFn_toLp (actual_covector_atlas_function_memLp A hA (r • u)),
      MemLp.coeFn_toLp (actual_covector_atlas_function_memLp A hA u),
      MeasureTheory.Lp.coeFn_smul r ((actual_covector_atlas_function_memLp A hA u).toLp _)] with x h h₁ h₂
    exact h.trans ((actual_covector_atlas_function_smul A r u x).trans
      (h₂.trans (congrArg (r • ·) h₁)).symm)

theorem actual_linear_covector_trace_represents (A : I→ActualCovectorPatch)
    (hA : ∀ x,∃ i,x∈(A i).region) (u : actualSmoothHeightL2Core) :
    ⇑(actualLinearCovectorTrace A hA u)=ᵐ[actualFourCoreQuietArea] actualCovectorAtlasFunction A u :=
  MemLp.coeFn_toLp (actual_covector_atlas_function_memLp A hA u)

/-- Exact energy in the existing L² codomain, integrated against the
actual quiet area, before any choice of active chart simplification. -/
theorem actual_linear_covector_trace_dirichlet_integral (A : I→ActualCovectorPatch)
    (hA : ∀ x,∃ i,x∈(A i).region) (u : actualSmoothHeightL2Core) :
    (∫ x,‖actualLinearCovectorTrace A hA u x‖^2 ∂actualFourCoreQuietArea)=
      ∫ x,actualCovectorAtlasEnergy A u x ∂actualFourCoreQuietArea :=
  AtlasTrace.actual_patch_l2_dirichlet_integral _ _ _ _ _ _ _
    (actual_covector_atlas_function_measurable A u) (actualWeightNonnegative A)
    (actualMetricPositiveOfWeight A hA) (actual_covector_atlas_energy_integrable A hA u)

#print axioms actual_covector_atlas_function_measurable
#print axioms actual_covector_atlas_energy_integrable
#print axioms actual_covector_atlas_function_add
#print axioms actual_covector_atlas_function_smul
#print axioms actual_covector_atlas_function_memLp
#print axioms actualLinearCovectorTrace
#print axioms actual_linear_covector_trace_represents
#print axioms actual_linear_covector_trace_dirichlet_integral
end SAQG.Full.Gravity.ProductScreen
end
