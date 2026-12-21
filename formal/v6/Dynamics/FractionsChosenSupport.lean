import Dynamics.FractionsJacobiConstruction
import Dynamics.FractionsGuideNoAtoms
import Dynamics.FractionsJacobiSpectral

/-! The actual guide law can supply the proposed finite support
observable without a fitted response: build the measured recurrence,
compress at R, and read the genuine eigenspectral weights. -/
namespace SAQG.Full.Dynamics.Fractions
open Set Filter MeasureTheory SAQG.Full.Dynamics
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1650000

theorem measured_jacobi_resolvent_spectral (A : MeasuredJacobi μ)
    (strictSupport : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1)
    (R : ℕ) (hR : 0<R) (active : ∀ j : Fin R,A.active j.val)
    (y₀ cStar c : ℝ) (hD : 0<y₀+cStar) (hc : 0<y₀+c) (hcStar : c≤cStar) :
    let D := y₀+cStar
    let q := (cStar-c)/D
    (1/D)*(∑' j : ℕ,q^j*compressedMoment A.J R hR (j+1))=
      ∑ i : Fin R,jacobiWeights A.J R hR i*(jacobiGap A.J R D cStar i+c)⁻¹ := by
  intro D q
  have hq₀ : 0≤q := div_nonneg (sub_nonneg.mpr hcStar) hD.le
  have hq₁ : q<1 := (div_lt_one₀ hD).2 (by linarith only [hc])
  let W := jacobiWeights A.J R hR
  let T := jacobiNodes A.J R
  have hT (i : Fin R) : T i∈Ioo (0:ℝ) 1 := A.jacobiNode_strict strictSupport R active i
  have hqt₀ (i : Fin R) : 0≤q*T i := mul_nonneg hq₀ (hT i).1.le
  have hqt₁ (i : Fin R) : q*T i<1 :=
    (mul_le_of_le_one_right hq₀ (hT i).2.le).trans_lt hq₁
  have hE (j : ℕ) :
      q^j*compressedMoment A.J R hR (j+1)=
        ∑ i : Fin R,(W i*T i)*(q*T i)^j := by
    rw [jacobi_compressedMoment_spectral,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change q^j*(W i*T i^(j+1))=(W i*T i)*(q*T i)^j
    rw [pow_succ,mul_pow]
    ring
  have hSum (i : Fin R) : Summable (fun j : ℕ=>(W i*T i)*(q*T i)^j) :=
    (summable_geometric_of_lt_one (hqt₀ i) (hqt₁ i)).mul_left _
  simp_rw [hE]
  rw [Summable.tsum_finsetSum (fun i _ => hSum i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tsum_mul_left,tsum_geometric_of_lt_one (hqt₀ i) (hqt₁ i)]
  let y := jacobiGap A.J R D cStar i
  have hy : y₀<y := A.jacobiGap_strict_above_atom strictSupport R active i y₀ cStar hD
  have hId := actual_transformed_resolvent_identity y₀ y cStar c hD hy hc
  dsimp only at hId
  have hBack : D/(y+cStar)=T i := by
    unfold y jacobiGap T
    rw [sub_add_cancel,div_div_eq_mul_div,mul_div_cancel_left₀ _ (show D≠0 from hD.ne')]
  change (y+c)⁻¹=(1/D)*((D/(y+cStar))/(1-q*(D/(y+cStar)))) at hId
  rw [hBack] at hId
  change (1/D)*((W i*T i)*(1-q*T i)⁻¹)=W i*(y+c)⁻¹
  rw [hId,div_eq_mul_inv]
  ring

theorem actual_guide_residual_resolvent_change (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (cStar c : ℝ)
    (hD : 0<guideF P 0+cStar) (hc : 0<guideF P 0+c) :
    let D := guideF P 0+cStar
    let q := (cStar-c)/D
    (∫ y,(y+c)⁻¹ ∂guideResidual P δ hδ hg)=
      (1/D)*(∫ t,t/(1-q*t) ∂guideTransformedResidual P δ hδ hg cStar) := by
  intro D q
  let y₀ := guideF P 0
  let ν := (guideCDF P δ hδ hg).measure
  let R := ν.restrict (Ioi y₀)
  let M := guideResidual P δ hδ hg
  let T := fun y : ℝ => D/(y+cStar)
  have hT : Measurable T := measurable_const.div (measurable_id.add_const _)
  have hF : Measurable (fun t : ℝ => t/(1-q*t)) :=
    measurable_id.div (measurable_const.sub (measurable_const.mul measurable_id))
  have hPos : ∀ᵐ y ∂M,y₀<y := by
    change ∀ᵐ y ∂((R univ)⁻¹ • R), y∈Ioi y₀
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioi) _
  change (∫ y,(y+c)⁻¹ ∂M)=(1/D)*(∫ t,t/(1-q*t) ∂M.map T)
  rw [integral_map hT.aemeasurable hF.aestronglyMeasurable,←integral_const_mul]
  apply integral_congr_ae
  exact hPos.mono (fun y hy => actual_transformed_resolvent_identity y₀ y cStar c hD hy hc)

theorem actual_guide_chosen_jacobi_spec (P : Support ℝ) (δ : ℝ) (hδ : 0<δ)
    (hg : ∀ j∈P.levels,δ≤j.mass^2) (cStar : ℝ) (hp : guideAtomWeight P<1)
    (hD : 0<guideF P 0+cStar) :
    ∃ A : MeasuredJacobi (guideTransformedResidual P δ hδ hg cStar),
    (∀ i,A.active i) ∧ ∀ (R : ℕ) (hR : 0<R) x c,0<guideF P 0+x → x≤c → c≤cStar →
      let D := guideF P 0+cStar
      let ζ := (cStar-x)/D
      let error := (∫ y,(y+c)⁻¹ ∂guideResidual P δ hδ hg)-
        ∑ i : Fin R,jacobiWeights A.J R hR i*(jacobiGap A.J R D cStar i+c)⁻¹
      0≤error ∧ error≤ζ^(2*R-1)/(guideF P 0+x) := by
  let μ := guideTransformedResidual P δ hδ hg cStar
  let hProb : IsProbabilityMeasure μ := actual_guide_transformed_probability P δ hδ hg cStar hp
  let hAtoms : NullSingletonClass μ := guide_transformed_residual_no_atoms P δ hδ hg cStar hD
  have hs : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1 := actual_guide_transformed_support P δ hδ hg cStar hD
  have hs' : ∀ᵐ t ∂μ,t∈Icc (0:ℝ) 1 := hs.mono (fun _ ht => ⟨ht.1.le,ht.2.le⟩)
  let A := actualMeasuredJacobi μ hs'
  refine ⟨A,(fun _ => rfl),?_⟩
  intro R hR x c hx hxc hc D ζ error
  have hOff := actual_guide_residual_resolvent_change P δ hδ hg cStar c hD
    (by linarith only [hx,hxc])
  have hFinite := measured_jacobi_resolvent_spectral A hs R hR (fun _ => rfl)
    (guideF P 0) cStar c hD (by linarith only [hx,hxc]) hc
  unfold error
  rw [hOff,←hFinite]
  exact measured_support_cutoff_original_prefactor A hs' R hR (guideF P 0) x c cStar hx hxc hc

#print axioms measured_jacobi_resolvent_spectral
#print axioms actual_guide_residual_resolvent_change
#print axioms actual_guide_chosen_jacobi_spec
end
end SAQG.Full.Dynamics.Fractions
