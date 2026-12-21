import Release.RecordConversionSchur
import Release.ActualRecordInverseCalibration

/-! Reduce the actual outgoing record measure in the manuscript's coupled
spectral pencil. The incident labels can encode the two channels. The
literal linear pencil equations are inputs, not their Schur-reduced answer. -/
namespace SAQG.Release.ActualRecordPencilReduction
open SAQG.Quantum SAQG.Full.Dynamics
open SAQG.Release.ReleasedMeasureUnique SAQG.Release.ActualInverseMoments
open SAQG.Release.InverseMoments SAQG.Release.ActualRecordInverseCalibration
open SAQG.Release.RecordConversionSchur
open Filter Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1350000

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace α]

theorem literal_record_pencil_has_denominator (S : SpectralPort ι)
    (M x a b δ η χ : ℝ) (hM : 0<M) (hx : 0≤x) (ha : 0<a) (hb : 0<b) (hδ : 0<δ)
    (hg : ∀ i, δ≤S.mass i^2) (N : Measure ℝ)
    (μ : Measure α) (energy : α→ℝ) (v G J : α→ℂ)
    (z ψ : ℂ) (hz : z.im<0) (Y : ℝ→ℂ) :
    let Q := mixedExposureShearMeasure S x a b δ hx hδ hg
    let F := MixedInverse.physicalInertia Q M
    let P := normalizedActualClamped Q
    let τ := 1/moment P 0 0
    let ν := ENNReal.ofReal F • N
    let d := fun s => (energy s:ℂ)+z
    let A := (τ:ℂ)*(∫ t : ℝ, ((t:ℂ)+z)⁻¹ ∂ν)
    let T := (η:ℂ)^2*(τ:ℂ)*(1-A)-(χ:ℂ)*z
    let B := (η:ℂ)*(τ:ℂ)*(∫ t : ℝ, Y t ∂ν) +
       ((η:ℂ)^2*(τ:ℂ)^2*(∫ t : ℝ, (t:ℂ)⁻¹ ∂ν)-(χ:ℂ)*z)*ψ
    let V := ∫ s, star (v s)*v s*(d s)⁻¹ ∂μ
    RetardedPresentation Q M F N →
    (∀ᵐ t : ℝ ∂ν, ((t:ℂ)+z)*Y t = -((η:ℂ)*(τ:ℂ)*ψ)) →
    (∀ᵐ s ∂μ, d s*G s+v s*B=J s) →
    ψ=(∫ s, star (v s)*G s ∂μ) →
    Integrable (fun s => star (v s)*(J s*(d s)⁻¹)) μ →
    Integrable (fun s => star (v s)*v s*(d s)⁻¹) μ →
    (1+T*V)*ψ = ∫ s, star (v s)*(J s*(d s)⁻¹) ∂μ := by
  intro Q F P τ ν d A T B V hRet hY hG hψ hI hV
  have hj : ∀ r : ℝ, (r:ℂ)+z≠0 := by
    intro r e
    have h := congrArg Complex.im e
    have hh : z.im=0 := by simpa using h
    exact hz.ne hh
  have hμ := actual_record_inverse_calibrated S M x a b δ hM hx ha hb hδ hg N hRet
  have hB : B=T*ψ :=
    eliminated_record_coefficient ν η τ χ z ψ Y hY (Eventually.of_forall hj) hμ
  have hRows : ∀ᵐ s ∂μ, G s = J s*(d s)⁻¹-T*ψ*(v s*(d s)⁻¹) := by
    filter_upwards [hG] with s hs
    rw [hB] at hs
    have hd : d s≠0 := hj (energy s)
    apply (mul_left_cancel₀ hd)
    field_simp [hd]
    linear_combination hs
  exact incident_overlap_denominator μ v (fun s => J s*(d s)⁻¹) G
    (fun s => (d s)⁻¹) T ψ hψ hRows hI hV

#print axioms literal_record_pencil_has_denominator
end
end SAQG.Release.ActualRecordPencilReduction
