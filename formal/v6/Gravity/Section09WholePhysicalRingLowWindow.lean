import Gravity.Section09ActualCorrectionRegularJet
import Gravity.MaterialNashLocalJetMask
import Gravity.MaterialNashRealNewtonChart

/-! §9, 2824–2836. One low Fourier neighborhood for the same actual
geometric/axial denominators on every supported native ring chart.
The chart-site and moved-site guards use the same moving raw jet as
the denominator decoder. No exterior rank premise. -/
open Set Filter Function Metric UnitAddTorus
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
namespace SAQG.Sections.Gravity.MaterialNash
open SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 1200
set_option linter.unusedSectionVars false

local notation "L" => Fin 4
local notation "T" => Torus L

private theorem one_positive_choice {ι : Type*} [Fintype ι] (a : ι→ℝ)
    (pos : ∀ i,0<a i) : ∃ δ>0, ∀ i,δ≤a i := by
  have H : (⋂ i,Iio (a i))∈𝓝 (0:ℝ) := Filter.iInter_mem.2 (fun i=>Iio_mem_nhds (pos i))
  obtain ⟨ε,e₀,e⟩ := Metric.mem_nhds_iff.mp H
  have Q : ε/2∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg (by positivity)]
    linarith
  exact ⟨ε/2,by positivity,fun i=>(Set.mem_iInter.mp (e Q) i).le⟩

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
local notation "Z" => (J→ℝ)

def correctionReferenceRead (background : TorusChannels L J) (z : T) : Z :=
  fun j => (background j z).re

theorem correction_reference_read_continuous (background : TorusChannels L J) :
    Continuous (correctionReferenceRead background) :=
  continuous_pi fun j => Complex.continuous_re.comp (background j).continuous

/-- Builds the exact openness and reference-support shapes of the
finite masked Fourier coefficient family and one radius valid across
the entire finite cover. The same raw jet controls both transformed
sites and all six actual denominator tests. The guards may include
additional literal coefficient domains. -/
theorem original_whole_physical_ring_common_low_window
    (background : TorusChannels L J)
    (word : J→List L) (pick : J→I) (order b : ℕ)
    (orders : ∀ j,(word j).length≤order) (base : order≤b)
    (mask : A→SmoothTorusField 3)
    (W : A→Set Z) (Wo : ∀ i,IsOpen (W i))
    (chart : A→Set Spacetime) (co : ∀ i,IsOpen (chart i))
    (D : A→Z→NativeCorrectionRegularJet) (dS : ∀ i,ContinuousOn (D i) (W i))
    (sites : A→Z→(Spacetime×Spacetime)) (sS : ∀ i,ContinuousOn (sites i) (W i))
    (referenceGuard : ∀ i z,z∈tsupport (mask i).val →
      correctionReferenceRead background z∈W i ∧
      sites i (correctionReferenceRead background z)∈chart i ×ˢ chart i)
    (p : ChartParameters) (d : Fin 4→MovingInput)
    (N : A→MovingInput→Fin 9→Tangent) (q : A→T→MovingInput)
    (referenceExact : ∀ i z,z∈tsupport (mask i).val →
      D i (correctionReferenceRead background z) =
        actualNativeCorrectionRegularJet p d (N i) (fun v=>(v,d 3)) (d 3)
          (fun _=>d 0) (fun _=>d 2) (q i z))
    (referenceNative : ∀ i z,z∈tsupport (mask i).val → OriginalNativeAxialCollarData p d (N i) (q i z))
    (referenceAxial : ∀ i z,z∈tsupport (mask i).val →
      actualTameNativeAxialDet p (fun v=>(v,d 3)) (d 3) (fun _=>d 0) (fun _=>d 2) (q i z)≠0) :
    ∃ r>0, ∃ margin>0, ∃ U : A→Set Z, ∃ K : A→Set Z,
      (∀ i,IsOpen (U i) ∧ IsCompact (K i) ∧ K i⊆U i) ∧
      (∀ i z,z∈tsupport (mask i).val → correctionReferenceRead background z∈U i) ∧
      (∀ i u,u∈U i →
        u∈W i ∧ sites i u∈chart i ×ˢ chart i ∧
        D i u∈nativeCorrectionRegularTube ∧ margin<correctionAbsoluteCurl (D i u) ∧
        ∀ j,margin < |correctionDenominator (D i u) j|) ∧
      ∀ x : RealRapidChannels L I,rrGrade b 0 x<r →
        ∀ i z,torusWrap z∈tsupport (mask i).val →
          realJetReadout (affinePhysicalJet background word pick x.forget) z∈K i := by
  let S (i : A) : Set T := tsupport (mask i).val
  let B := correctionReferenceRead background
  have BS : Continuous B := correction_reference_read_continuous background
  have C (i : A) : IsCompact (S i) := isClosed_closure.isCompact
  have BW (i : A) : MapsTo B (S i) (W i) := fun z hz=>(referenceGuard i z hz).1
  have R (i : A) (z : T) (hz : z∈S i) : D i (B z)∈nativeCorrectionRegularTube := by
    rw [referenceExact i z hz]
    exact original_actual_native_correction_regular_jet p d (N i) (fun v=>(v,d 3)) (d 3)
      (fun _=>d 0) (fun _=>d 2) (q i z) (referenceNative i z hz) (referenceAxial i z hz)
  have one (i : A) : ∃ m>0, ∃ V : Set NativeCorrectionRegularJet,
      IsOpen V ∧ MapsTo (D i ∘ B) (S i) V ∧
        ∀ u∈V,∀ j,m < |correctionDenominator u j| := by
    let E := (D i ∘ B) '' S i
    have CE : IsCompact E := (C i).image_of_continuousOn ((dS i).comp BS.continuousOn (BW i))
    have RE : E⊆nativeCorrectionRegularTube := by
      rintro _ ⟨z,hz,rfl⟩
      exact R i z hz
    obtain ⟨m,mp,V,Vo,EV,MV⟩ := original_native_correction_regular_compact_margin E CE RE
    exact ⟨m,mp,V,Vo,fun z hz=>EV ⟨z,hz,rfl⟩,MV⟩
  choose m m0 V Vo RV M using one
  obtain ⟨margin,margin0,gm⟩ := one_positive_choice m m0
  let U₁ (i : A) := W i ∩ (D i) ⁻¹' V i
  let U (i : A) := U₁ i ∩ (sites i) ⁻¹' (chart i ×ˢ chart i)
  have U₁o (i : A) : IsOpen (U₁ i) := (dS i).isOpen_inter_preimage (Wo i) (Vo i)
  have Uo (i : A) : IsOpen (U i) := ((sS i).mono (inter_subset_left)).isOpen_inter_preimage
    (U₁o i) ((co i).prod (co i))
  have BU (i : A) : MapsTo B (S i) (U i) := by
    intro z hz
    exact ⟨⟨(referenceGuard i z hz).1,RV i hz⟩,(referenceGuard i z hz).2⟩
  choose ρ ρ0 K KC KU KRead using (fun i : A=>
    original_open_low_grade_keeps_jet_regular_on_mask background word pick order b orders base
      (S i) (C i) (U i) (Uo i) (BU i))
  obtain ⟨r,r0,gr⟩ := one_positive_choice ρ ρ0
  refine ⟨r,r0,margin,margin0,U,K,fun i=>⟨Uo i,KC i,KU i⟩,BU,?_,?_⟩
  · intro i u hu
    have sh (j : Fin 6) : margin < |correctionDenominator (D i u) j| :=
      (gm i).trans_lt (M i _ hu.1.2 j)
    have reg : D i u∈nativeCorrectionRegularTube :=
      fun j=>abs_pos.mp (margin0.trans (sh j))
    have curl : correctionAbsoluteCurl (D i u)≥0 :=
      Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have cur : correctionDenominator (D i u) 4=correctionAbsoluteCurl (D i u) := rfl
    have hv := sh 4
    rw [cur,abs_of_nonneg curl] at hv
    exact ⟨hu.1.1,hu.2,reg,hv,sh⟩
  · intro x hx i z hz
    exact KRead i x.forget (hx.trans_le (gr i)) z hz

#print axioms correction_reference_read_continuous
#print axioms original_whole_physical_ring_common_low_window

end
end SAQG.Sections.Gravity.MaterialNash
