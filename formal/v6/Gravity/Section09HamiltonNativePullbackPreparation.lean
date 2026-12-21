import Gravity.Section09HamiltonPackedDonorInput
import Gravity.Section09HamiltonDirectPackedRead
import Gravity.Section09HamiltonActualAxialInverse

/-! Exact finite kernel used before invoking the donor correction.
The moved rows, weight at the inverse image, and the *same* inverse
Jacobian occur in the tensor contraction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
open Set Matrix
open scoped ContDiff BigOperators
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.MaterialExterior
local notation "d" => originalMaterialSpacetimeDirections
local notation "e" => originalMaterialSpacetimeDual

def inverseJetDirection (j : JetSlot (Fin 4)→ℝ) (v : TorusCover) : TorusCover :=
  fun i => ∑ a,v a*j (some a,i)

theorem original_inverse_jet_direction_exact (a : TorusCover→TorusCover)
    (q v : TorusCover) :
    inverseJetDirection (actualFirstJet a q) v = fderiv ℝ a q v := by
  have A : v = ∑ i,v i • coverAxis i := by
    ext i
    simp [coverAxis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  conv_rhs => rw [A,map_sum]
  ext i
  simp [inverseJetDirection,actualFirstJet,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

def actualInverseJetJacobian (j : JetSlot (Fin 4)→ℝ) (i l : Fin 4) : ℝ :=
  let v := packedNativeChart (d l)
  e i (spacetimeChart.symm (v+inverseJetDirection j v),(d l).2)

theorem original_inverse_jet_jacobian_uses_actual_axial_map
    (a : TorusCover→TorusCover) (q : TorusCover) (ha : DifferentiableAt ℝ a q) (i l : Fin 4) :
    actualInverseJetJacobian (actualFirstJet a q) i l =
      actualMaterialCoordinateJacobian (hActualAxialMap (fun x=>x+a x))
        d e (hNormalizedSite q) i l := by
  have C := (hasFDerivAt_id q).add ha.hasFDerivAt
  have same : spacetimeChart (hNormalizedSite q).1=q := spacetimeChart.apply_symm_apply q
  have Y := C.comp_continuousLinearMap_of_eq spacetimeChart.toContinuousLinearMap same
  have S := spacetimeChart.symm.toContinuousLinearMap.hasFDerivAt.comp (hNormalizedSite q).1 Y
  change actualInverseJetJacobian (actualFirstJet a q) i l =
    e i (fderiv ℝ (actualAxialSpacetimeExtension (inChart spacetimeChart (fun x=>x+a x)))
      (hNormalizedSite q) (d l))
  have D : DifferentiableAt ℝ (inChart spacetimeChart (fun x=>x+a x)) (hNormalizedSite q).1 :=
    S.differentiableAt
  rw [original_actual_spacetime_extension_derivative _ _ D, show
     fderiv ℝ (inChart spacetimeChart (fun x=>x+a x)) (hNormalizedSite q).1 = _ from S.fderiv]
  simp only [actualInverseJetJacobian, original_inverse_jet_direction_exact]
  rfl

def actualInversePullbackKernel (z : ((JetSlot (Fin 4)→ℝ)×(ℝ×(HamiltonPhysicalRow→ℝ)))) :
    MaterialSmallMatrix :=
  Matrix.of fun i l => ∑ a,∑ b,
    (actualInverseJetJacobian z.1 a i*actualInverseJetJacobian z.1 b l)*
      (z.2.1*(decodeHamiltonPhysical z.2.2).1 a b)

theorem original_inverse_pullback_kernel_smooth_row (i l : Fin 4) :
    ContDiff ℝ ∞ (fun z => actualInversePullbackKernel z i l) := by
  have J (i l : Fin 4) : ContDiff ℝ ∞ (fun j => actualInverseJetJacobian j i l) := by
    let v := packedNativeChart (d l)
    have F : ContDiff ℝ ∞ (fun j => inverseJetDirection j v) := by
      apply contDiff_pi.mpr
      intro b
      exact ContDiff.sum (fun a _ => contDiff_const.mul (contDiff_apply ℝ _ (some a,b)))
    exact (e i).contDiff.comp
      (((spacetimeChart.symm.toContinuousLinearMap.contDiff).comp (contDiff_const.add F)).prodMk
        contDiff_const)
  have M (a b : Fin 4) : ContDiff ℝ ∞
      (fun r : HamiltonPhysicalRow→ℝ => (decodeHamiltonPhysical r).1 a b) := by
    fin_cases a <;> fin_cases b <;> exact contDiff_apply ℝ _ _
  simp only [actualInversePullbackKernel,Matrix.of_apply]
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  exact (((J a i).comp contDiff_fst).mul ((J b l).comp contDiff_fst)).mul
    (contDiff_snd.fst.mul ((M a b).comp contDiff_snd.snd))

theorem original_prepared_donor_metric_uses_inverse_jet_and_moved_request
    {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    (T : PhysicalTarget F) (a : TorusCover→TorusCover) (k : F)
    (wgt : MovingInput→ℝ) (q : TorusCover) (ha : DifferentiableAt ℝ a q) :
    actualPreparedDonorMetric T (fun x=>x+a x) d e wgt k (hNormalizedSite q) =
      actualInversePullbackKernel
        (actualFirstJet a q, wgt (hNormalizedSite (q+a q)),T.read k (q+a q)) := by
  ext i l
  simp only [actualPreparedDonorMetric,actualInversePullbackKernel,actualMaterialTensorPullback,
    Matrix.of_apply, targetMetricShare, Matrix.smul_apply,smul_eq_mul,
    original_Hamilton_normalized_moved_site, actualNativeElevenMetric]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [original_inverse_jet_jacobian_uses_actual_axial_map a q ha,
      original_inverse_jet_jacobian_uses_actual_axial_map a q ha]
  rw [show spacetimeChart (hNormalizedSite (q+a q)).1=q+a q from spacetimeChart.apply_symm_apply _]

#print axioms original_prepared_donor_metric_uses_inverse_jet_and_moved_request
#print axioms original_inverse_pullback_kernel_smooth_row
end SAQG.Sections.Gravity.Hamilton09
