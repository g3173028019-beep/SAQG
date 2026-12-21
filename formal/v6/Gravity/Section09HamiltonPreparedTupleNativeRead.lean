import Gravity.Section09HamiltonPreparedTuple
import Gravity.Section09HamiltonPeriodicRightReadback
import Gravity.Section09ActualCorrectionDirectionalJetPair

/-! Genuine material and forcing projections of the common periodic
tuple, including ordered derivative slots. On the two chosen native
germs the periodic mark and inverse metric read the original donor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
open Set Filter Matrix
open scoped Topology ContDiff Matrix
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

def preparedTupleMaterialProjection :
    (PreparedPackedRow→ℝ)→L[ℝ](HamiltonCoord→ℝ) :=
  (LinearMap.pi fun i : HamiltonCoord=>LinearMap.proj (Sum.inl i)).toContinuousLinearMap

def preparedTupleForcingProjection :
    (PreparedPackedRow→ℝ)→L[ℝ](PreparedForcingRow→ℝ) :=
  (LinearMap.pi fun i : PreparedForcingRow=>LinearMap.proj (Sum.inr i)).toContinuousLinearMap

def preparedTupleForcingJetRoute (n : ℕ) :
    CorrectionJet (PreparedPackedRow→ℝ) n→ₗ[ℝ]CorrectionJet (PreparedForcingRow→ℝ) n :=
  LinearMap.pi fun j=>preparedTupleForcingProjection.toLinearMap.comp (LinearMap.proj j)

def preparedTupleMaterialJetRoute (n : ℕ) :
    CorrectionJet (PreparedPackedRow→ℝ) n→ₗ[ℝ]CorrectionJet (HamiltonCoord→ℝ) n :=
  LinearMap.pi fun j=>preparedTupleMaterialProjection.toLinearMap.comp (LinearMap.proj j)

theorem original_prepared_periodic_force_route_true_jet
    (u : TorusCover→PreparedPackedRow→ℝ) (hu : ContDiff ℝ ∞ u) (n : ℕ) (q : TorusCover) :
    preparedTupleForcingJetRoute n (actualCorrectionDirectionalJet coverAxis n u q)=
      actualCorrectionDirectionalJet coverAxis n (preparedTupleForcingProjection ∘ u) q :=
  (original_actual_directional_jet_map coverAxis u preparedTupleForcingProjection n
      isOpen_univ hu.contDiffOn (mem_univ q)).symm

theorem original_prepared_periodic_material_route_true_jet
    (u : TorusCover→PreparedPackedRow→ℝ) (hu : ContDiff ℝ ∞ u) (n : ℕ) (q : TorusCover) :
    preparedTupleMaterialJetRoute n (actualCorrectionDirectionalJet coverAxis n u q)=
      actualCorrectionDirectionalJet coverAxis n (preparedTupleMaterialProjection ∘ u) q :=
  (original_actual_directional_jet_map coverAxis u preparedTupleMaterialProjection n
      isOpen_univ hu.contDiffOn (mem_univ q)).symm

private theorem decoded_metric_weight
    (a : HamiltonPhysicalRow→ℝ) (w : ℝ) :
    (decodeHamiltonPhysical (w • a)).1=w • (decodeHamiltonPhysical a).1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem original_inverseMetricRowKernel_reads_actual_donor
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (T : PhysicalTarget F) (a : TorusCover→TorusCover) (q : TorusCover)
    (k : F) (wgt : MovingInput→ℝ) (ha : DifferentiableAt ℝ a q) (i : HamiltonMetricRows) :
    inverseMetricRowKernel (actualFirstJet a q,wgt (hNormalizedSite (q+a q)) • T.read k (q+a q)) i=
    actualPreparedDonorMetric T (fun x=>x+a x) originalMaterialSpacetimeDirections
      originalMaterialSpacetimeDual wgt k (hNormalizedSite q) i.1 i.2 := by
  rw [original_prepared_donor_metric_uses_inverse_jet_and_moved_request T a k wgt q ha]
  unfold inverseMetricRowKernel actualInversePullbackKernel
  simp only [Matrix.of_apply,decoded_metric_weight,Matrix.smul_apply,smul_eq_mul,one_mul]

variable {E F A J M P : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup P] [Module ℝ P] [UniformSpace P]

theorem original_actual_prepared_tuple_forcing_reads_native_donor
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (w : PhysicalTargetWeight) (z : E×F) (D : ValidPackedDonor)
    (hΦ : D.Φ=commonPackedAxialInverse S A₀ z.1)
    (hd : D.L.d=originalMaterialSpacetimeDirections) (he : D.dual=originalMaterialSpacetimeDual)
    (q : TorusCover)
    (base : D.wgt (hNormalizedSite q)=w.value q)
    (moved : D.wgt (hNormalizedSite (D.Φ q))=w.value (D.Φ q)) :
    preparedTupleForcingProjection
      (P₀.read (actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ w z) q)=
      D.preparedDonorCoverForcing T z.2 q := by
  let a:=packedActualAxialInverse A₀ (commonPackedAxialState S A₀ z.1)
  have A0 : D.Φ=fun x=>x+A₀.read a x := hΦ
  have P := original_actual_periodic_prepared_tuple_material_metric_mark
    S T A₀ J₀ M₀ P₀ w z q
  funext r
  cases r with
  | none =>
    refine P.2.2.trans ?_
    change w.value q*T.read z.2 q none = D.wgt (hNormalizedSite q)*
      T.read z.2 (spacetimeChart (hNormalizedSite q).1) none
    rw [base,show spacetimeChart (hNormalizedSite q).1=q from spacetimeChart.apply_symm_apply q]
  | some i =>
    refine (P.2.1 i).trans ?_
    change inverseMetricRowKernel
      (actualFirstJet (A₀.read a) q, w.value (q+A₀.read a q) • T.read z.2 (q+A₀.read a q)) i =
      actualPreparedDonorMetric T D.Φ D.L.d D.dual D.wgt z.2 (hNormalizedSite q) i.1 i.2
    have wEq : w.value (q+A₀.read a q)=D.wgt (hNormalizedSite (q+A₀.read a q)) :=
      (congrArg (fun f : TorusCover→TorusCover=>D.wgt (hNormalizedSite (f q))) A0).symm.trans
        (moved.trans (congrArg (fun f : TorusCover→TorusCover=>w.value (f q)) A0))
      |>.symm
    rw [wEq,A0,hd,he]
    exact original_inverseMetricRowKernel_reads_actual_donor T (A₀.read a) q z.2 D.wgt
      ((A₀.smooth a).differentiable (by simp) q) i

theorem original_actual_prepared_tuple_forcing_jet_reads_native_donor
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (w : PhysicalTargetWeight) (z : E×F) (D : ValidPackedDonor)
    (hΦ : D.Φ=commonPackedAxialInverse S A₀ z.1)
    (hd : D.L.d=originalMaterialSpacetimeDirections) (he : D.dual=originalMaterialSpacetimeDual)
    (n : ℕ) (q : TorusCover)
    (germ : ∀ᶠ y in 𝓝 q,D.wgt (hNormalizedSite y)=w.value y ∧
      D.wgt (hNormalizedSite (D.Φ y))=w.value (D.Φ y)) :
    let b := actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ w z
    preparedTupleForcingJetRoute n (actualCorrectionDirectionalJet coverAxis n (P₀.read b) q)=
      actualCorrectionDirectionalJet coverAxis n (D.preparedDonorCoverForcing T z.2) q := by
  intro b
  rw [original_prepared_periodic_force_route_true_jet (P₀.read b) (P₀.smooth b)]
  have h : preparedTupleForcingProjection ∘ P₀.read b=ᶠ[𝓝 q]D.preparedDonorCoverForcing T z.2 :=
    germ.mono (fun y h=>original_actual_prepared_tuple_forcing_reads_native_donor
      S T A₀ J₀ M₀ P₀ w z D hΦ hd he y h.1 h.2)
  exact (original_actual_directional_jet_congr_germ coverAxis n h).eq_of_nhds

#print axioms original_prepared_periodic_force_route_true_jet
#print axioms original_prepared_periodic_material_route_true_jet
#print axioms original_inverseMetricRowKernel_reads_actual_donor
#print axioms original_actual_prepared_tuple_forcing_reads_native_donor
#print axioms original_actual_prepared_tuple_forcing_jet_reads_native_donor
end SAQG.Sections.Gravity.Hamilton09
