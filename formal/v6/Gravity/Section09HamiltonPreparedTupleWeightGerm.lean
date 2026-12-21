import Gravity.Section09HamiltonPreparedTupleNativeRead
import Gravity.Section09HamiltonPackedDonorGlobalSlope

/-! The cylinder-local donor weight agrees with its genuine periodic
section near both actual evaluation points. The inverse can move a
point outside the support, but no different translated support can
then be read: the asymmetric radius sum, not a second cutoff, is what
excludes that copy. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Filter Metric
open scoped Topology
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask

private theorem no_shift_of_small_support
    (c q : TorusCover) (r : ℝ) (j : Lattice)
    (h : dist q c+r<1) (inJ : q-latticeVector j∈closedBall c r) : j=0 := by
  have hr : ‖q-latticeVector j-c‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using inJ
  have eq : latticeVector j=(q-c)-(q-latticeVector j-c) := by abel
  have D : ‖latticeVector j‖≤dist q c+r := by
    rw [eq,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (le_refl _) hr)
  funext i
  have H : |(j i : ℝ)|<1 := (norm_le_pi_norm (latticeVector j) i).trans_lt (D.trans_lt h)
  have lo : (-1:ℤ)<j i := by exact_mod_cast (abs_lt.mp H).1
  have hi : j i<(1:ℤ) := by exact_mod_cast (abs_lt.mp H).2
  change j i=0
  omega

theorem original_periodized_weight_agrees_at_asymmetric_native_site
    (f : TorusCover→ℝ) (c : TorusCover) (r : ℝ)
    (zero : ∀ q∉closedBall c r,f q=0) (q : TorusCover) (h : dist q c+r<1) :
    periodize (fun z : ℝ×TorusCover=>f z.2) (0,q)=f q := by
  change ∑ᶠ j : Lattice,f (q-latticeVector j)=f q
  have E : (∑ᶠ j : Lattice,f (q-latticeVector j))=f (q-latticeVector 0) := by
    apply finsum_eq_single
    intro j hj
    exact zero _ (fun m=>hj (no_shift_of_small_support c q r j h m))
  simpa only [latticeVector_zero,sub_zero] using E

namespace ValidPackedDonor

theorem original_periodic_donor_weight_at_asymmetric_native_site
    (D : ValidPackedDonor) (q : TorusCover) (h : dist q D.center+D.radius<1) :
    D.originalPeriodicDonorWeight.value q=D.wgt (hNormalizedSite q) := by
  apply original_periodized_weight_agrees_at_asymmetric_native_site
    (fun x=>D.wgt (hNormalizedSite x)) D.center D.radius _ q h
  intro y hy
  by_contra H
  apply hy
  have J := D.support (D.projection (hNormalizedSite y) (subset_tsupport _ H))
  change spacetimeChart (spacetimeChart.symm y)∈closedBall D.center D.radius at J
  rwa [spacetimeChart.apply_symm_apply] at J

theorem original_periodic_donor_weight_two_actual_germs
    (D : ValidPackedDonor) (q : TorusCover)
    (h : dist q D.center+D.radius+D.slack<1) :
    ∀ᶠ a in 𝓝 q,
      D.wgt (hNormalizedSite a)=D.originalPeriodicDonorWeight.value a ∧
      D.wgt (hNormalizedSite (D.Φ a))=D.originalPeriodicDonorWeight.value (D.Φ a) := by
  have C : Continuous (fun a : TorusCover=>dist a D.center+D.radius+D.slack) :=
    ((continuous_id.dist continuous_const).add continuous_const).add continuous_const
  have G : ∀ᶠ a in 𝓝 q,dist a D.center+D.radius+D.slack<1 :=
    C.continuousAt.eventually_lt continuousAt_const h
  refine G.mono fun a ha=>⟨(D.original_periodic_donor_weight_at_asymmetric_native_site a (by
    linarith [D.slackNonneg])).symm,?_⟩
  have R : dist (D.Φ a) a≤D.slack := by
    have V := D.moved (D.Φ a)
    rw [D.right a,dist_comm] at V
    exact V
  have E := (dist_triangle (D.Φ a) a D.center).trans (add_le_add R (le_refl (dist a D.center)))
  exact (D.original_periodic_donor_weight_at_asymmetric_native_site (D.Φ a) (by linarith)).symm

theorem original_periodic_donor_weight_two_germs_on_small_chart
    (D : ValidPackedDonor) (ρ : ℝ) (small : ρ<1/2) (q : TorusCover)
    (hq : q∈closedBall D.center ρ) :
    ∀ᶠ a in 𝓝 q,
      D.wgt (hNormalizedSite a)=D.originalPeriodicDonorWeight.value a ∧
      D.wgt (hNormalizedSite (D.Φ a))=D.originalPeriodicDonorWeight.value (D.Φ a) :=
  D.original_periodic_donor_weight_two_actual_germs q
    (by linarith [mem_closedBall.mp hq,D.small])

end ValidPackedDonor

variable {E F A J M P : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup F] [Module ℝ F] [UniformSpace F]
  [AddCommGroup A] [Module ℝ A] [UniformSpace A]
  [AddCommGroup J] [Module ℝ J] [UniformSpace J]
  [AddCommGroup M] [Module ℝ M] [UniformSpace M]
  [AddCommGroup P] [Module ℝ P] [UniformSpace P]

theorem original_prepared_periodic_tuple_force_jet_on_donor_chart
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (z : E×F) (D : ValidPackedDonor)
    (hΦ : D.Φ=commonPackedAxialInverse S A₀ z.1)
    (hd : D.L.d=originalMaterialSpacetimeDirections) (he : D.dual=originalMaterialSpacetimeDual)
    (n : ℕ) (ρ : ℝ) (small : ρ<1/2) (q : TorusCover) (hq : q∈closedBall D.center ρ) :
    let b := actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ D.originalPeriodicDonorWeight z
    preparedTupleForcingJetRoute n (actualCorrectionDirectionalJet coverAxis n (P₀.read b) q)=
      actualCorrectionDirectionalJet coverAxis n (D.preparedDonorCoverForcing T z.2) q :=
  original_actual_prepared_tuple_forcing_jet_reads_native_donor S T A₀ J₀ M₀ P₀
    D.originalPeriodicDonorWeight z D hΦ hd he n q
    (D.original_periodic_donor_weight_two_germs_on_small_chart ρ small q hq)

theorem original_prepared_periodic_tuple_material_jet_exact
    (S : RealTorusCinf PackedSectionSlot E) (T : PhysicalTarget F)
    (A₀ : RealTorusCinf (Fin 4) A) (J₀ : RealTorusCinf (JetSlot (Fin 4)) J)
    (M₀ : RealTorusCinf HamiltonMetricRows M) (P₀ : RealTorusCinf PreparedPackedRow P)
    (z : E×F) (w : PhysicalTargetWeight) (n : ℕ) (q : TorusCover) :
    let b := actualPeriodicPreparedDonorTuple S T A₀ J₀ M₀ P₀ w z
    preparedTupleMaterialJetRoute n (actualCorrectionDirectionalJet coverAxis n (P₀.read b) q)=
      actualCorrectionDirectionalJet coverAxis n (fun x i=>S.read z.1 x (.inl (.inl i))) q := by
  intro b
  rw [original_prepared_periodic_material_route_true_jet (P₀.read b) (P₀.smooth b)]
  have E : preparedTupleMaterialProjection ∘ P₀.read b=fun x i=>S.read z.1 x (.inl (.inl i)) := by
    funext x i
    exact (original_actual_periodic_prepared_tuple_material_metric_mark S T A₀ J₀ M₀ P₀ w z x).1 i
  rw [E]

#print axioms original_periodized_weight_agrees_at_asymmetric_native_site
#print axioms ValidPackedDonor.original_periodic_donor_weight_two_actual_germs
#print axioms ValidPackedDonor.original_periodic_donor_weight_two_germs_on_small_chart
#print axioms original_prepared_periodic_tuple_force_jet_on_donor_chart
#print axioms original_prepared_periodic_tuple_material_jet_exact
end SAQG.Sections.Gravity.Hamilton09
