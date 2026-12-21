import Foundation.LoadedNormalPrincipal
import Foundation.AmbientProperJunctionStress
import Foundation.CutDiagonalGauss

/-! Long manuscript lines 609–629. The written rest-frame characteristic
speed, barotropic derivative and travel time are computed from the
genuine loaded constitutive stress. The timelike rest frame is an
explicit hypothesis, not inferred for a single null stream. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem realCutTracePair_self_nonneg (A : Mat3) (hA : star A = -A) : 0 ≤ cutTracePair A A := by
  have he : cutTracePair A A = (Matrix.trace (star A*A)).re := by
    rw [hA,neg_mul,Matrix.trace_neg,Complex.neg_re]
    rfl
  rw [he]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  change 0 ≤ Complex.reCLM (∑ i : Fin 3, ∑ j : Fin 3, star (A j i)*A j i)
  simp only [map_sum,Complex.reCLM_apply]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (star (A j i)*A j i).re
  rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem loadedCurrentGram_eval_nonneg (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart)
    (r : PlaneVector ℝ) : 0 ≤ (loadedCurrentGram (current U p nullU) (current U p nullV)).eval r := by
  let L := current U p nullU
  let R := current U p nullV
  let J : Mat3 := r.u • L+r.v • R
  have hmem : J ∈ su3SourceSpace := su3SourceSpace.add_mem
    (su3SourceSpace.smul_mem r.u (current_mem_su3SourceSpace U p nullU))
    (su3SourceSpace.smul_mem r.v (current_mem_su3SourceSpace U p nullV))
  have he : (loadedCurrentGram L R).eval r = cutTracePair J J := by
    simp only [loadedCurrentGram,Sym2.eval,J,cutTracePair_add_left,cutTracePair_add_right,
      cutTracePair_smul_left,cutTracePair_smul_right]
    rw [cutTracePair_comm R L]
    ring
  rw [he]
  exact realCutTracePair_self_nonneg J hmem.1

def normalizedRestMetric : Sym2 ℝ := ⟨-1,0,1⟩

noncomputable def restLoadedGamma (κ : ℝ) (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) : Sym2 ℝ :=
  loadedCompactGamma κ normalizedRestMetric (current U p nullU) (current U p nullV)

noncomputable def restLoadedStress (T κ : ℝ) (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) : Sym2 ℝ :=
  ribbonSheetContravariantStress T normalizedRestMetric (restLoadedGamma κ U p)

theorem normalizedRestMetric_det : normalizedRestMetric.det = -1 := by
  norm_num [normalizedRestMetric,Sym2.det]

theorem restLoadedStress_cofactor (T κ : ℝ) (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart)
    (hΓ : (restLoadedGamma κ U p).det < 0) :
    let Γ := restLoadedGamma κ U p
    let b := T/Real.sqrt (-Γ.det)
    restLoadedStress T κ U p = ⟨b*Γ.ss,-b*Γ.ts,b*Γ.tt⟩ := by
  let Γ := restLoadedGamma κ U p
  have hq : normalizedRestMetric.det < 0 := by rw [normalizedRestMetric_det]; norm_num
  have he := (ribbonSheetContravariantStress_volume_factor T normalizedRestMetric Γ hq hΓ).trans
    (auxKineticValues_regular_explicit T 1 Γ hΓ)
  have hOne (A : Sym2 ℝ) : auxScale 1 A = A := by cases A <;> simp [auxScale]
  simp only [normalizedRestMetric_det,neg_neg,Real.sqrt_one,mul_one,hOne] at he
  exact he

theorem restLoaded_total_data (T κ : ℝ) (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart)
    (hT : 0 < T) (hκ : 0 ≤ κ) (hΓ : (restLoadedGamma κ U p).det < 0)
    (hRest : (restLoadedStress T κ U p).ts = 0) (hρ : 0 < (restLoadedStress T κ U p).tt) :
    let Γ := restLoadedGamma κ U p
    let A := restLoadedStress T κ U p
    let ρ := A.tt
    let τ := -A.ss
    let c := Real.sqrt (τ/ρ)
    ρ*τ = T^2 ∧ 0 < τ ∧ T ≤ ρ ∧ 0 < c ∧ c ≤ 1 ∧ c = T/ρ ∧
      c^2 = τ/ρ ∧ c^2 = T^2/ρ^2 ∧ Γ.eval ⟨1,c⟩ = 0 ∧ Γ.eval ⟨1,-c⟩ = 0 ∧
      (∀ d : ℝ, d/c=d*ρ/T) ∧
      HasDerivAt (fun z : ℝ => -(T^2)/z) (T^2/ρ^2) ρ := by
  let Γ := restLoadedGamma κ U p
  let A := restLoadedStress T κ U p
  let ρ := A.tt
  let τ := -A.ss
  let c := Real.sqrt (τ/ρ)
  have hρ0 : ρ ≠ 0 := hρ.ne'
  let f := T/Real.sqrt (-Γ.det)
  have hf : 0 < f := div_pos hT (Real.sqrt_pos.2 (neg_pos.mpr hΓ))
  have hq : normalizedRestMetric.det < 0 := by rw [normalizedRestMetric_det]; norm_num
  have hdet := ribbonSheetContravariantStress_mixed_det T normalizedRestMetric Γ hq hΓ
  change A.det*normalizedRestMetric.det = T^2 at hdet
  rw [normalizedRestMetric_det] at hdet
  have hProd : ρ*τ = T^2 := by
    have hz : A.ts = 0 := hRest
    unfold Sym2.det at hdet
    rw [hz] at hdet
    change A.tt*(-A.ss)=_
    nlinarith
  have hpos : 0 < ρ*τ := by rw [hProd]; positivity
  have hτ : 0 < τ := pos_of_mul_pos_right hpos hρ.le
  have hRatio : 0 < τ/ρ := div_pos hτ hρ
  have hc : 0 < c := Real.sqrt_pos.2 hRatio
  have hcSq : c^2 = τ/ρ := Real.sq_sqrt hRatio.le
  have hA : A = ⟨f*Γ.ss,-f*Γ.ts,f*Γ.tt⟩ := restLoadedStress_cofactor T κ U p hΓ
  have h0 : ρ = f*Γ.ss := congrArg Sym2.tt hA
  change A.ts = 0 at hRest
  have h1 : 0 = -f*Γ.ts := by
    have h := congrArg Sym2.ts hA
    rwa [hRest] at h
  have h2 : -τ = f*Γ.tt := by
    change -(-A.ss) = _
    simpa only [neg_neg] using congrArg Sym2.ss hA
  have hCone (r : PlaneVector ℝ) (hr : ρ*r.v^2 = τ*r.u^2) : Γ.eval r = 0 := by
    have he : f*Γ.eval r = ρ*r.v^2-τ*r.u^2 := by
      unfold Sym2.eval
      linear_combination -r.v^2*h0+2*r.u*r.v*h1-r.u^2*h2
    rw [hr,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_left hf.ne'
  have hr : ρ*c^2 = τ*1^2 := by
    rw [hcSq,one_pow,mul_one]
    calc
      ρ*(τ/ρ) = τ*(ρ/ρ) := by ring
      _ = τ := by simp only [div_self hρ0,mul_one]
  have hPlus : Γ.eval ⟨1,c⟩ = 0 := hCone ⟨1,c⟩ hr
  have hMinus : Γ.eval ⟨1,-c⟩ = 0 := hCone ⟨1,-c⟩ (by simpa only [neg_sq] using hr)
  let sheet : SheetMetric ℝ :=
    ⟨normalizedRestMetric,loadedCurrentGram (current U p nullU) (current U p nullV),κ⟩
  have hp : sheet.q.eval ⟨1,c⟩ = -κ*sheet.compactGram.eval ⟨1,c⟩ :=
    sheet.projected_characteristic ⟨1,c⟩ hPlus
  have hpNon : 0 ≤ sheet.compactGram.eval ⟨1,c⟩ := loadedCurrentGram_eval_nonneg U p ⟨1,c⟩
  have hcSqle : c^2 ≤ 1 := by
    change normalizedRestMetric.eval ⟨1,c⟩ = _ at hp
    have hh := mul_nonneg hκ hpNon
    have hEval : normalizedRestMetric.eval ⟨1,c⟩ = c^2-1 := by
      norm_num [normalizedRestMetric,Sym2.eval]
      ring
    rw [hEval] at hp
    linarith only [hp,hh]
  have hcLe : c ≤ 1 := by
    by_contra hn
    have h : 0 < c*(c-1) := mul_pos hc (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith
  have hcs : c^2 = (T/ρ)^2 := by
    rw [hcSq,div_pow]
    calc
      τ/ρ = (τ*ρ)/ρ^2 := by field_simp [hρ0] <;> ring
      _ = T^2/ρ^2 := by rw [mul_comm τ ρ,hProd]
  have hce : c = T/ρ := by
    have hmul : (c-T/ρ)*(c+T/ρ)=0 := by
      linear_combination hcs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (add_pos hc (div_pos hT hρ)).ne')
  have hρT : T ≤ ρ := by
    rw [hce] at hcLe
    exact (div_le_one hρ).mp hcLe
  have hTravel (d : ℝ) : d/c = d*ρ/T := by
    rw [hce]
    field_simp [hρ.ne',hT.ne']
  have hPressure : HasDerivAt (fun z : ℝ => -(T^2)/z) (T^2/ρ^2) ρ := by
    have hInv := hasDerivAt_inv hρ.ne'
    have h := HasDerivAt.const_mul (-(T^2)) hInv
    simpa only [div_eq_mul_inv,neg_mul_neg] using h
  exact ⟨hProd,hτ,hρT,hc,hcLe,hce,hcSq,hcs.trans (div_pow _ _ _),hPlus,hMinus,hTravel,hPressure⟩

theorem restLoaded_index_coefficient (T κ : ℝ) (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart)
    (hΓ : (restLoadedGamma κ U p).det < 0)
    (hRest : (restLoadedStress T κ U p).ts = 0) (r : PlaneVector ℝ) :
    let Γ := restLoadedGamma κ U p
    let A := restLoadedStress T κ U p
    ((-T)/2)*Real.sqrt (-Γ.det)*(auxiliaryInverse Γ).eval r =
      (A.tt*r.u^2-(-A.ss)*r.v^2)/2 := by
  let Γ := restLoadedGamma κ U p
  let A := restLoadedStress T κ U p
  have hq : normalizedRestMetric.det < 0 := by rw [normalizedRestMetric_det]; norm_num
  have he := ribbonSheetContravariantStress_volume_factor T normalizedRestMetric Γ hq hΓ
  have h0 := congrArg Sym2.tt he
  have h1 := congrArg Sym2.ts he
  have h2 := congrArg Sym2.ss he
  simp only [normalizedRestMetric_det,neg_neg,Real.sqrt_one,auxScale,one_mul,auxKineticValues] at h0 h1 h2
  change A.tt=(-T)*1*Real.sqrt (-Γ.det)*(auxiliaryInverse Γ).tt at h0
  change A.ts=(-T)*1*Real.sqrt (-Γ.det)*(auxiliaryInverse Γ).ts at h1
  change A.ss=(-T)*1*Real.sqrt (-Γ.det)*(auxiliaryInverse Γ).ss at h2
  change A.ts = 0 at hRest
  change ((-T)/2)*Real.sqrt (-Γ.det)*(auxiliaryInverse Γ).eval r =
    (A.tt*r.u^2-(-A.ss)*r.v^2)/2
  unfold Sym2.eval
  linear_combination -(r.u^2/2)*h0-r.u*r.v*h1-(r.v^2/2)*h2+r.u*r.v*hRest

#print axioms loadedCurrentGram_eval_nonneg
#print axioms restLoaded_total_data
#print axioms restLoaded_index_coefficient

end SAQG.Foundation.WessZumino
