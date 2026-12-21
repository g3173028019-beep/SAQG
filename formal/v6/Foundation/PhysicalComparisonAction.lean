import Foundation.NullEmbeddingPolyakov
import Foundation.GaugedWZBox
import Foundation.ContactColorCap
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The literal original §2 physical comparison action on an actual
registered finite collection of chart ribbons and proper-time meeting
states. The physical face current is the trace of the same genuine
SU(3) extension used in the oriented WZ bulk/boundary term. Geometric
and reference sectors are independent deliberately prescribed actions. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def comparisonKappa (T ℏ : ℝ) (k : ℕ) : ℝ := ((k:ℝ)*ℏ)/(4*Real.pi*T)

theorem original_comparison_calibration (T ℏ : ℝ) (k : ℕ) (hT : T≠0) :
    T*comparisonKappa T ℏ k=(k:ℝ)*ℏ/(4*Real.pi) := by
  unfold comparisonKappa
  field_simp [hT,Real.pi_ne_zero]

def comparisonFacePoint (z : ℝ) (p : NullEmbedChart) : Space3 := ![p.1,p.2,z]

def comparisonFaceGamma (Q : NullTargetMetric E) (X : NullEmbedChart→E)
    (U : SmoothSU3 Space3) (A : ChartConnection Space3) (κ z : ℝ) (p : NullEmbedChart) : Sym2 ℝ :=
  (SheetMetric.mk (nullEmbedMetricGram Q X p)
    (gaugeCutGram U A (comparisonFacePoint z p) (spaceBasis 0) (spaceBasis 1)) κ).loaded

def comparisonRibbonArea (Q : NullTargetMetric E) (X : NullEmbedChart→E)
    (U : SmoothSU3 Space3) (A : ChartConnection Space3) (T κ z : ℝ)
    (u₀ u₁ v₀ v₁ : ℝ) : ℝ :=
  ∫ u in u₀..u₁,∫ v in v₀..v₁,-T*Real.sqrt (-(comparisonFaceGamma Q X U A κ z (u,v)).det)

def comparisonRibbonAction (Q : NullTargetMetric E) (X : NullEmbedChart→E)
    (U : SmoothSU3 Space3) (A : ChartConnection Space3)
    (T ℏ : ℝ) (k : ℕ) (o : EndSide) (a b : Space3) : ℝ :=
  comparisonRibbonArea Q X U A T (comparisonKappa T ℏ k) (b 2) (a 0) (b 0) (a 1) (b 1) +
    (o.sign:ℝ)*(k:ℝ)*ℏ*(localVectorGaugedWZ U A a b).re/(12*Real.pi)

theorem actual_comparison_face_same_gauged_current (Q : NullTargetMetric E) (X : NullEmbedChart→E)
    (U G : SmoothSU3 Space3) (A : ChartConnection Space3) (κ z : ℝ) (p : NullEmbedChart) :
    comparisonFaceGamma Q X (vectorGauge G U) (gaugeConnection G A) κ z p=
      comparisonFaceGamma Q X U A κ z p :=
  loadedGaugeCut_invariant G U A (nullEmbedMetricGram Q X p) κ
    (comparisonFacePoint z p) (spaceBasis 0) (spaceBasis 1)

theorem actual_comparison_sheet_action_gauge (Q : NullTargetMetric E) (X : NullEmbedChart→E)
    (U G : SmoothSU3 Space3) (A : ChartConnection Space3)
    (hA : ∀ u,Continuous (fun x=>A x u)) (T ℏ : ℝ) (k : ℕ) (o : EndSide)
    (a b : Space3) (hab : a≤b) :
    comparisonRibbonAction Q X (vectorGauge G U) (gaugeConnection G A) T ℏ k o a b=
      comparisonRibbonAction Q X U A T ℏ k o a b := by
  unfold comparisonRibbonAction comparisonRibbonArea
  simp_rw [actual_comparison_face_same_gauged_current]
  rw [localVectorGaugedWZ_invariant G U A hA a b hab]

theorem actual_comparison_sheet_reverse_orientation (Q : NullTargetMetric E) (X : NullEmbedChart→E)
    (U : SmoothSU3 Space3) (A : ChartConnection Space3)
    (T ℏ : ℝ) (k : ℕ) (o : EndSide) (a b : Space3) :
    comparisonRibbonAction Q X U A T ℏ k o.reverse a b+
      comparisonRibbonAction Q X U A T ℏ k o a b=
      2*comparisonRibbonArea Q X U A T (comparisonKappa T ℏ k) (b 2) (a 0) (b 0) (a 1) (b 1) := by
  unfold comparisonRibbonAction
  rw [EndSide.sign_reverse]
  ring

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {I C : Type} [Fintype I] [Fintype C]

/-- One finite comparison per actually indexed channel. L, P and
core endomorphisms act on the prescribed common space; domain
closure of the continuous collar remains its separate representation. -/
def comparisonEndpointHamiltonian (core : K→ₗ[ℂ]K)
    (lamWork : I→ℝ) (comparison : I→K→ₗ[ℂ]K)
    (J : C→ℝ) (accepted : C→K→ₗ[ℂ]K) : K→ₗ[ℂ]K :=
  core+
    (∑ i,(lamWork i:ℂ) • (comparison i).comp (comparison i))+
    ∑ c,(J c:ℂ) • (LinearMap.id-accepted c)

/-- Source's shape and color acceptance projectors share the same
registered contact factor, rather than being separate experiments. -/
def comparisonShapeColorProjector {A B : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (S : A→ₗ[ℂ]A) (C : B→ₗ[ℂ]B) :
    TensorProduct ℂ A B→ₗ[ℂ]TensorProduct ℂ A B :=
  TensorProduct.map S C

def comparisonEndpointLagrangian (ℏ : ℝ) (ψ Dψ : K) (H : K→ₗ[ℂ]K) : ℝ :=
  (((ℏ:ℂ)*Complex.I)*inner ℂ ψ Dψ-inner ℂ ψ (H ψ)).re

def comparisonProperEndpointIntegral (ℏ : ℝ) (ψ Dψ : ℝ→K) (H : ℝ→K→ₗ[ℂ]K)
    (τ₀ τ₁ : ℝ) : ℝ :=
  ∫ τ in τ₀..τ₁,comparisonEndpointLagrangian ℏ (ψ τ) (Dψ τ) (H τ)

/-- The two classical inputs stay separate; in particular there is
no extra additive vacuum term beside the supplied geometry action. -/
def actualPhysicalComparisonTotal {R M : Type} [Fintype R] [Fintype M]
    (Sgeom Sref : ℝ) (sheet : R→ℝ) (meeting : M→ℝ) : ℝ :=
  Sgeom+Sref+(∑ i,sheet i)+∑ j,meeting j

theorem actualPhysicalComparisonTotal_reindexed {R R' M M' : Type}
    [Fintype R] [Fintype R'] [Fintype M] [Fintype M']
    (e : R≃R') (f : M≃M') (Sgeom Sref : ℝ) (sheet : R'→ℝ) (meeting : M'→ℝ) :
    actualPhysicalComparisonTotal Sgeom Sref (sheet ∘ e) (meeting ∘ f)=
      actualPhysicalComparisonTotal Sgeom Sref sheet meeting := by
  unfold actualPhysicalComparisonTotal
  rw [Fintype.sum_equiv e (sheet ∘ e) sheet (fun _=>rfl),
    Fintype.sum_equiv f (meeting ∘ f) meeting (fun _=>rfl)]

#print axioms original_comparison_calibration
#print axioms actual_comparison_face_same_gauged_current
#print axioms actual_comparison_sheet_action_gauge
#print axioms actual_comparison_sheet_reverse_orientation
#print axioms actualPhysicalComparisonTotal_reindexed
end
end SAQG.Foundation.WessZumino
