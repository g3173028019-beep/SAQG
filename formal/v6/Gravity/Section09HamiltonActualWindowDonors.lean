import Gravity.Section09HamiltonPackedAxialBundle
import Gravity.Section09HamiltonPackedTransverseDonor
import Gravity.Section09HamiltonGuardedRawDonor

/-! The moving donor dictionaries are the actual current physical Sites
with one fixed transverse target cutoff at each chart, and the one
common packed axial forward/inverse. Their regularity follows from the
literal fourth-jet guard, not from independent donor choices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1500
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.Hamilton09
open SAQG.Sections.Gravity.MaterialGramConnection SAQG.Sections.Gravity.MaterialGramConnection.Moving9
open SAQG.Sections.Gravity.Smooth9 SAQG.Sections.Gravity.Smooth9.RingMask
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder

variable {I J E AC : Type*}
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup AC] [Module ℝ AC] [UniformSpace AC]
  {O : I→Set Spacetime}

def chartTransverseDonorWeight
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (b : ContDiffBump (0:FieldOffsets)) :
    MovingInput→ℝ :=
  fun q=>originalNativeTargetWeight (physicalChartDomains O) A C (cover spacetimeChart q)*b q.2

theorem chartTransverseDonorWeight_smooth
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (C : NativeMaskChart (physicalChartDomains O)) (b : ContDiffBump (0:FieldOffsets)) :
    ContDiff ℝ ∞ (chartTransverseDonorWeight A C b) :=
  ((original_native_target_weight_smooth (physicalChartDomains O) A C).comp
    (cover spacetimeChart).contDiff).mul (b.contDiff.comp contDiff_snd)

theorem original_actual_moving_window_donors
    (S : RealTorusCinf PackedSectionSlot E) (Ax : RealTorusCinf (Fin 4) AC)
    (A : FiniteNativeMaskAtlas (physicalChartDomains O) normalizedRing)
    (Cj : J→NativeMaskChart (physicalChartDomains O)) (b : J→ContDiffBump (0:FieldOffsets))
    (p : ChartParameters) (C : PhysicalDonorKernelCharts p)
    (L : E→J→Site MovingInput) (V : J→Set MovingInput)
    (U : Set E) (ref : E) (h0 : ref∈U)
    (sameP : ∀ x∈U,∀ i,(L x i).p=p)
    (sameD : ∀ x∈U,∀ i,(L x i).d=originalMaterialSpacetimeDirections)
    (valid : ∀ x∈U,∀ i,(L x i).Valid (V i))
    (guard : ∀ x∈U,∀ i,MapsTo (L x i).physicalFourthJet (V i)
      (ringWholeProfileGuard p C.profile C.decoder C.mark))
    (inside : ∀ x∈U,∀ i,transportedTargetSupport (hActualAxialMap (commonPackedAxialInverse S Ax x))
      (chartTransverseDonorWeight A (Cj i) (b i))⊆V i)
    (smallAx : ∀ x∈U,commonPackedAxialState S Ax x∈packedAxialSmallSet Ax)
    (slack : J→ℝ) (slackN : ∀ i,0≤slack i)
    (cap : ∀ x∈U,∀ i,‖Ax.jetOnUnitCell 0 (commonPackedAxialState S Ax x)‖≤slack i)
    (small : ∀ i,(Cj i).bump.rOut+slack i<1/2) :
    ∃ D : E→J→ValidPackedDonor, ∀ x∈U,∀ i,
      (D x i).L=L x i ∧ (D x i).L.p=p ∧
      (D x i).L.d=originalMaterialSpacetimeDirections ∧ (D x i).region=V i ∧
      (D x i).Ψ=commonPackedAxialAdvance S Ax x ∧ (D x i).Φ=commonPackedAxialInverse S Ax x ∧
      (D x i).dual=originalMaterialSpacetimeDual ∧
      (D x i).θ=originalNativeTargetWeight (physicalChartDomains O) A (Cj i) ∧
      (D x i).wgt=chartTransverseDonorWeight A (Cj i) (b i) ∧
      (D x i).center=(Cj i).center ∧ (D x i).radius=(Cj i).bump.rOut ∧ (D x i).slack=slack i ∧
      MapsTo (D x i).L.physicalFourthJet (D x i).region
        (ringWholeProfileGuard p C.profile C.decoder C.mark) := by
  classical
  let build (x : E) (hx : x∈U) (i : J) : ValidPackedDonor := by
    let W := chartTransverseDonorWeight A (Cj i) (b i)
    let θ := originalNativeTargetWeight (physicalChartDomains O) A (Cj i)
    have hp : (L x i).p=p := sameP x hx i
    have G : MapsTo (L x i).physicalFourthJet (V i)
        (ringWholeProfileGuard (L x i).p C.profile C.decoder C.mark) := by
      rw [hp]; exact guard x hx i
    have P : SmoothPhysicalProfileChart (L x i).p C.profile := by rw [hp]; exact C.chart
    have Q : ∀ q∈C.decoder,AnalyticFieldAt (movingLaboratory (L x i).p)
        (movingU (L x i).p) (movingInv (L x i).p) q := by
      rw [hp]; exact C.analytic
    have M : ContDiffOn ℝ ∞ (movingActualMark (L x i).p) C.mark := by
      rw [hp]; exact C.markSmooth
    have coefficients := (L x i).original_valid_actual_donor_coefficient_smoothness
      (valid x hx i) G C.profileOpen P C.decoderOpen Q C.markOpen M
    obtain ⟨left,right,sΦ,_,_,_,_⟩ := original_actual_main_axial_inverse_bundle S Ax x (smallAx x hx)
    have sΨ : ContDiff ℝ ∞ (commonPackedAxialAdvance S Ax x) :=
      contDiff_id.add (Ax.smooth (commonPackedAxialState S Ax x))
    exact {
      L := L x i
      region := V i
      valid := valid x hx i
      Ψ := commonPackedAxialAdvance S Ax x
      Φ := commonPackedAxialInverse S Ax x
      left := left
      right := right
      smoothΨ := sΨ
      smoothΦ := sΦ
      dual := originalMaterialSpacetimeDual
      θ := θ
      wgt := W
      smoothWeight := chartTransverseDonorWeight_smooth A (Cj i) (b i)
      projection := original_transverse_donor_target_support_projection θ (b i) W (fun _=>rfl)
      inside := inside x hx i
      center := (Cj i).center
      radius := (Cj i).bump.rOut
      slack := slack i
      slackNonneg := slackN i
      support := original_native_target_weight_closed_support (physicalChartDomains O) A (Cj i)
      moved := fun q=>(original_common_axial_two_displacements S Ax x (smallAx x hx)
        (slack i) (cap x hx i) q).1
      small := small i
      xCoeff := fun j=>coefficients.1 _
      axialCoeff := coefficients.2 }
  let D := fun x i => if hx : x∈U then build x hx i else build ref h0 i
  refine ⟨D,?_⟩
  intro x hx i
  simp only [D,dite_eq_left hx]
  exact ⟨rfl,sameP x hx i,sameD x hx i,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,guard x hx i⟩

#print axioms chartTransverseDonorWeight_smooth
#print axioms original_actual_moving_window_donors
end SAQG.Sections.Gravity.Hamilton09
