import Release.ReleasedIntervalInversion
import Release.ReleasedAnalyticIdentity
import Mathlib.Topology.Algebra.Module.Cardinality

/-! A single released measure, not independent witnesses for its low- and
high-energy bands. Positivity and the finite inverse-moment tail suffice
for uniqueness from the physical retarded representation. No full
absolute continuity or assumption that individual endpoints are atomless. -/
namespace SAQG.Release.ReleasedMeasureUnique
open MeasureTheory Set Filter
open SAQG.Quantum SAQG.Full.Dynamics SAQG.Release.MeasuredTimelike
open SAQG.Release.ReleasedIntervalInversion SAQG.Release.ReleasedAnalyticIdentity
open SAQG.Release.Boundary
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Use a single dense set of continuity endpoints for both measures. -/
theorem positive_measure_eq_of_poisson (N J : Measure ℝ)
    (hN : ∀ᵐ t ∂N, 0≤t) (hJ : ∀ᵐ t ∂J, 0≤t)
    (iN : Integrable (fun t : ℝ => (t+1)⁻¹) N)
    (iJ : Integrable (fun t : ℝ => (t+1)⁻¹) J)
    (h : ∀ s ε : ℝ, 0<ε →
      (∫ t, Boundary.poisson s ε t ∂N) = ∫ t, Boundary.poisson s ε t ∂J) :
    N=J := by
  haveI : IsLocallyFiniteMeasure N := weightedTail_locallyFinite N hN iN
  haveI : IsLocallyFiniteMeasure J := weightedTail_locallyFinite J hJ iJ
  let A := {t : ℝ | 0<N {t}} ∪ {t : ℝ | 0<J {t}}
  have cN : {t : ℝ | 0<N {t}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ:=N) (g:=id) measurable_id
  have cJ : {t : ℝ | 0<J {t}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ:=J) (g:=id) measurable_id
  have hd : Dense Aᶜ := (show A.Countable from cN.union cJ).dense_compl ℝ
  obtain ⟨D,hDA,hDC,hDD⟩ := hd.exists_countable_dense_subset
  have hzero (t : ℝ) (ht : t∈D) : N {t}=0 ∧ J {t}=0 := by
    have hz := hDA ht
    change ¬(0<N {t} ∨ 0<J {t}) at hz
    exact ⟨le_antisymm (le_of_not_gt (fun hp => hz (Or.inl hp))) bot_le,
      le_antisymm (le_of_not_gt (fun hp => hz (Or.inr hp))) bot_le⟩
  have EqIoc (l r : ℝ) (hl : l∈D) (hr : r∈D) (hlt : l<r) :
      N (Ioc l r)=J (Ioc l r) := by
    have h₁ := interval_stieltjes_inversion N hN iN l r hlt (hzero l hl).1 (hzero r hr).1
    have h₂ := interval_stieltjes_inversion J hJ iJ l r hlt (hzero l hl).2 (hzero r hr).2
    have hE : (fun ε : ℝ => ∫ s in Ioc l r, ∫ t, Boundary.poisson s ε t ∂J) =ᶠ[𝓝[>]0]
      (fun ε : ℝ => ∫ s in Ioc l r, ∫ t, Boundary.poisson s ε t ∂N) := by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s _
      exact (h s ε hε).symm
    have he := tendsto_nhds_unique h₁ (h₂.congr' hE)
    have hreal : N.real (Ioc l r)=J.real (Ioc l r) :=
      mul_left_cancel₀ Real.pi_ne_zero he
    exact (ENNReal.toReal_eq_toReal_iff' measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne).1 hreal
  let C : Set (Set ℝ) := {T | ∃ l∈D, ∃ r∈D, l<r ∧ Ioc l r=T}
  have hCgen : borel ℝ = .generateFrom C := hDD.borel_eq_generateFrom_Ioc_mem
  have hCC : C.Countable := by
    have h1 : (⋃ (l∈D) (r∈D) (_ : l<r), {Ioc l r} : Set (Set ℝ)).Countable :=
      hDC.biUnion fun l _ => hDC.biUnion fun r _ => countable_iUnion fun _ => countable_singleton _
    convert h1 using 1
    change C = _
    ext T
    simp [C,eq_comm,and_comm,and_left_comm,and_assoc]
  have hCPi : IsPiSystem C := by
    rintro _ ⟨l,hl,r,hr,hlr,rfl⟩ _ ⟨u,hu,v,hv,huv,rfl⟩ hnon
    rcases hnon with ⟨z,hz₁,hz₂⟩
    have hl' : max l u ∈ D := max_rec' (fun z => z∈D) hl hu
    have hr' : min r v ∈ D := min_rec' (fun z => z∈D) hr hv
    have hzL : max l u < z := max_lt hz₁.1 hz₂.1
    have hzR : z ≤ min r v := le_min hz₁.2 hz₂.2
    exact ⟨max l u,hl',min r v,hr',hzL.trans_le hzR,Ioc_inter_Ioc.symm⟩
  refine Measure.ext_of_generateFrom_of_cover_subset
    (BorelSpace.measurable_eq.trans hCgen) hCPi Subset.rfl hCC ?_ ?_ ?_
  · refine sUnion_eq_univ_iff.2 fun x => ?_
    obtain ⟨l,hl,hlx⟩ := hDD.exists_lt x
    obtain ⟨r,hr,hxr⟩ := hDD.exists_gt x
    exact ⟨Ioc l r,⟨l,hl,r,hr,hlx.trans hxr,rfl⟩,hlx,hxr.le⟩
  · rintro _ ⟨l,hl,r,hr,hlr,rfl⟩
    exact measure_Ioc_lt_top.ne
  · rintro _ ⟨l,hl,r,hr,hlr,rfl⟩
    exact EqIoc l r hl hr hlr

private theorem denom_add (s ε y : ℝ) :
    (y:ℂ)+Boundary.denominator s ε 0 = Boundary.denominator s ε y := by
  unfold Boundary.denominator
  push_cast
  ring

private theorem inv_denom_im (s ε y : ℝ) :
    ((Boundary.denominator s ε y)⁻¹).im = Boundary.poisson s ε y := by
  simp [Boundary.denominator,Boundary.poisson,Complex.inv_im,Complex.normSq_apply,
    Complex.mul_im,Complex.mul_re,pow_two]

def RetardedPresentation (Q : PositiveShearMeasure) (M F : ℝ) (N : Measure ℝ) : Prop :=
  (∀ᵐ y ∂N, 0≤y) ∧
  ∀ z ∈ retardedDomain, Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) N ∧
    (clampedComplex Q M z)⁻¹ = ((F:ℂ)*z)⁻¹+(∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂N)

private theorem retarded_inverse_tail (Q : PositiveShearMeasure) (M F : ℝ)
    (N : Measure ℝ) (hN : RetardedPresentation Q M F N) :
    Integrable (fun t : ℝ => (t+1)⁻¹) N := by
  have h₁ : (1:ℂ) ∈ retardedDomain := Or.inl (by norm_num)
  have H := (hN.2 1 h₁).1.re
  refine H.congr (ae_of_all _ fun t => ?_)
  change (((t:ℂ)+1)⁻¹).re=(t+1)⁻¹
  push_cast [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_inv]
  rfl

theorem retarded_presentation_unique (Q : PositiveShearMeasure) (M F : ℝ)
    (N J : Measure ℝ) (hN : RetardedPresentation Q M F N)
    (hJ : RetardedPresentation Q M F J) : N=J := by
  apply positive_measure_eq_of_poisson N J hN.1 hJ.1
    (retarded_inverse_tail Q M F N hN) (retarded_inverse_tail Q M F J hJ)
  intro s ε he
  let z := Boundary.denominator s ε 0
  obtain ⟨hiN,hEqN⟩ := hN.2 z (timelike_retarded_mem s ε he)
  obtain ⟨hiJ,hEqJ⟩ := hJ.2 z (timelike_retarded_mem s ε he)
  have H := congrArg Complex.im (add_left_cancel (hEqN.symm.trans hEqJ))
  have h₁ := Complex.imCLM.integral_comp_comm hiN
  have h₂ := Complex.imCLM.integral_comp_comm hiJ
  change (∫ y : ℝ, (((y:ℂ)+z)⁻¹).im ∂N) =
    (∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂N).im at h₁
  change (∫ y : ℝ, (((y:ℂ)+z)⁻¹).im ∂J) =
    (∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂J).im at h₂
  rw [← h₁,← h₂] at H
  simpa only [z,denom_add,inv_denom_im] using H

#print axioms positive_measure_eq_of_poisson
#print axioms retarded_presentation_unique
end
end SAQG.Release.ReleasedMeasureUnique
