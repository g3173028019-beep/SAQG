import Foundation.AmbientRibbonStressVariation
import Foundation.ProperJunctionScalarIntegral

/-! Lines 554–559, 576–589. The metric-independent local proper-mass
sector of a real timelike junction contributes its own worldline stress.
The actual variation and finite assembly use the same normalized
Dirac pushforward as the ribbon; any additional independently
metric-dependent local action would have its own variation. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

noncomputable def ribbonSheetContravariantStress (T : ℝ) (q Γ : Sym2 ℝ) : Sym2 ℝ :=
  auxScale ((-T)*Real.sqrt (-Γ.det)/Real.sqrt (-q.det)) (auxiliaryInverse Γ)

theorem ribbonSheetContravariantStress_mixed_det (T : ℝ) (q Γ : Sym2 ℝ)
    (hq : q.det < 0) (hΓ : Γ.det < 0) :
    (ribbonSheetContravariantStress T q Γ).det*q.det = T^2 := by
  let a := Real.sqrt (-q.det)
  let b := Real.sqrt (-Γ.det)
  have ha : 0 < a := Real.sqrt_pos.2 (neg_pos.mpr hq)
  have hb : 0 < b := Real.sqrt_pos.2 (neg_pos.mpr hΓ)
  have hqa : q.det = -a^2 := by
    have h := Real.sq_sqrt (neg_nonneg.mpr hq.le)
    linarith
  have hΓb : Γ.det = -b^2 := by
    have h := Real.sq_sqrt (neg_nonneg.mpr hΓ.le)
    linarith
  have hDetInv : (auxiliaryInverse Γ).det = (Γ.det)⁻¹ := by
    unfold auxiliaryInverse SAQG.Foundation.Sym2.det
    change Γ.ss/(Γ.tt*Γ.ss-Γ.ts*Γ.ts)*(Γ.tt/(Γ.tt*Γ.ss-Γ.ts*Γ.ts))-
      (-Γ.ts/(Γ.tt*Γ.ss-Γ.ts*Γ.ts))*(-Γ.ts/(Γ.tt*Γ.ss-Γ.ts*Γ.ts)) =
        (Γ.tt*Γ.ss-Γ.ts*Γ.ts)⁻¹
    field_simp [show Γ.tt*Γ.ss-Γ.ts*Γ.ts ≠ 0 from hΓ.ne] <;> ring
  have hScaled (r : ℝ) (G : Sym2 ℝ) : (auxScale r G).det = r^2*G.det := by
    unfold auxScale SAQG.Foundation.Sym2.det
    ring
  change (auxScale ((-T)*b/a) (auxiliaryInverse Γ)).det*q.det = _
  rw [hScaled,hDetInv,hqa,hΓb]
  field_simp [ha.ne',hb.ne'] <;> ring

theorem ribbonSheetContravariantStress_volume_factor (T : ℝ) (q Γ : Sym2 ℝ)
    (hq : q.det < 0) (hΓ : Γ.det < 0) :
    auxScale (Real.sqrt (-q.det)) (ribbonSheetContravariantStress T q Γ) =
      auxKineticValues T 1 Γ := by
  have hqρ : Real.sqrt (-q.det) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr hq)).ne'
  let I := auxiliaryInverse Γ
  let a := Real.sqrt (-q.det)
  let b := Real.sqrt (-Γ.det)
  have hC (x : ℝ) : a*(((-T)*b/a)*x) = ((-T)*1)*b*x := by
    field_simp [show a ≠ 0 from hqρ] <;> ring
  change (⟨a*(((-T)*b/a)*I.tt),a*(((-T)*b/a)*I.ts),a*(((-T)*b/a)*I.ss)⟩ : Sym2 ℝ) =
    ⟨(-T*1)*b*I.tt,(-T*1)*b*I.ts,(-T*1)*b*I.ss⟩
  rw [hC,hC,hC]

theorem ambientRibbonStressComponent_from_printed_sheet_stress (T κ : ℝ)
    (g : StressSpacetime → StressCovariant) (X : NullEmbedChart → StressSpacetime)
    (U : SmoothSU3 NullEmbedChart) (p : NullEmbedChart) (i j : Fin 4)
    (hq : (ambientStressPullback g X p).det < 0)
    (hΓ : (ambientRibbonGamma κ g X U p).det < 0) :
    let q := ambientStressPullback g X p
    let Γ := ambientRibbonGamma κ g X U p
    let A := ribbonSheetContravariantStress T q Γ
    let u := nullEmbedJet X p nullU
    let v := nullEmbedJet X p nullV
    ambientRibbonStressComponent T κ g X U i j p = Real.sqrt (-q.det)*
      (A.tt*u i*u j+A.ts*(u i*v j+v i*u j)+A.ss*v i*v j) := by
  let q := ambientStressPullback g X p
  let Γ := ambientRibbonGamma κ g X U p
  let A := ribbonSheetContravariantStress T q Γ
  let u := nullEmbedJet X p nullU
  let v := nullEmbedJet X p nullV
  let a := Real.sqrt (-q.det)
  let b := Real.sqrt (-Γ.det)
  have he := (ribbonSheetContravariantStress_volume_factor T q Γ hq hΓ).trans
    (auxKineticValues_regular_explicit T 1 Γ hΓ)
  have h0 := congrArg Sym2.tt he
  have h1 := congrArg Sym2.ts he
  have h2 := congrArg Sym2.ss he
  change a*A.tt = T*1/b*Γ.ss at h0
  change a*A.ts = -(T*1/b)*Γ.ts at h1
  change a*A.ss = T*1/b*Γ.tt at h2
  change (T/b)*(Γ.ss*u i*u j-Γ.ts*(u i*v j+v i*u j)+Γ.tt*v i*v j) =
    a*(A.tt*u i*u j+A.ts*(u i*v j+v i*u j)+A.ss*v i*v j)
  linear_combination -u i*u j*h0-(u i*v j+v i*u j)*h1-v i*v j*h2

noncomputable def properJunctionVelocity (Z : ℝ → StressSpacetime) (p : ℝ) : StressSpacetime :=
  fderiv ℝ Z p 1

noncomputable def properJunctionNormSq (g : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (p : ℝ) : ℝ :=
  -ambientStressPair (g (Z p)) (properJunctionVelocity Z p) (properJunctionVelocity Z p)

noncomputable def properJunctionDensity (g : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (p : ℝ) : ℝ :=
  (-M p)*Real.sqrt (properJunctionNormSq g Z p)

noncomputable def properJunctionAction (g : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  ∫ p in S, properJunctionDensity g Z M p

noncomputable def properJunctionStressComponent (g : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (i j : Fin 4) (p : ℝ) : ℝ :=
  M p/Real.sqrt (properJunctionNormSq g Z p)*properJunctionVelocity Z p i*properJunctionVelocity Z p j

noncomputable def properJunctionStressTest (g H : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  ∫ p in S, ∑ i, ∑ j, properJunctionStressComponent g Z M i j p*
    ∫ x, H x i j ∂Measure.dirac (Z p)

noncomputable def properJunctionStressMeasure (g : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (S : Set ℝ) (i j : Fin 4) : SignedMeasure StressSpacetime :=
  (((volume : Measure ℝ).restrict S).withDensityᵥ (properJunctionStressComponent g Z M i j)).map Z

theorem properJunctionStress_is_pushforward (g : StressSpacetime → StressCovariant)
    (hg : Continuous g) (Z : ℝ → StressSpacetime) (hZ : ContDiff ℝ 2 Z)
    (M : ℝ → ℝ) (hM : Continuous M) (S : Set ℝ) (hS : IsCompact S)
    (hD : ∀ p ∈ S, 0 < properJunctionNormSq g Z p) (i j : Fin 4)
    (C : Set StressSpacetime) (hC : MeasurableSet C) :
    properJunctionStressMeasure g Z M S i j C =
      ∫ p in S ∩ Z ⁻¹' C, properJunctionStressComponent g Z M i j p := by
  have hz : Measurable Z := hZ.continuous.measurable
  have hP : MeasurableSet (Z ⁻¹' C) := hz hC
  have hv : Continuous (properJunctionVelocity Z) :=
    (ContinuousLinearMap.apply ℝ StressSpacetime 1).continuous.comp (hZ.fderiv_right (m := 1) (by decide)).continuous
  have hDcont : Continuous (properJunctionNormSq g Z) :=
    (ambientStressPair_cont _ _ _ (hg.comp hZ.continuous) hv hv).neg
  have hi : Continuous (fun t => properJunctionVelocity Z t i) := (continuous_apply i).comp hv
  have hj : Continuous (fun t => properJunctionVelocity Z t j) := (continuous_apply j).comp hv
  have hr : ContinuousOn (properJunctionStressComponent g Z M i j) S :=
    ((hM.continuousOn.div (Real.continuous_sqrt.comp hDcont).continuousOn
      (fun p hp => (Real.sqrt_pos.2 (hD p hp)).ne')).mul hi.continuousOn).mul hj.continuousOn
  rw [properJunctionStressMeasure,VectorMeasure.map_apply _ hz hC,
    withDensityᵥ_apply (hr.integrableOn_compact hS) hP,Measure.restrict_restrict hP,inter_comm]

theorem properJunctionDensity_hasDerivAt (g H : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (t p : ℝ)
    (hD : 0 < properJunctionNormSq (ambientMetricAffine g H t) Z p) :
    HasDerivAt (fun s => properJunctionDensity (ambientMetricAffine g H s) Z M p)
      (M p/(2*Real.sqrt (properJunctionNormSq (ambientMetricAffine g H t) Z p))*
        ambientStressPair (H (Z p)) (properJunctionVelocity Z p) (properJunctionVelocity Z p)) t := by
  let R := ambientStressPair (g (Z p)) (properJunctionVelocity Z p) (properJunctionVelocity Z p)
  let J := ambientStressPair (H (Z p)) (properJunctionVelocity Z p) (properJunctionVelocity Z p)
  have he (s : ℝ) : properJunctionNormSq (ambientMetricAffine g H s) Z p = -(R+s*J) := by
    unfold properJunctionNormSq
    rw [ambientStressPair_affine]
  have hJ : HasDerivAt (fun s : ℝ => s*J) J t := by simpa using (hasDerivAt_id t).mul_const J
  have hN : HasDerivAt (fun s => properJunctionNormSq (ambientMetricAffine g H s) Z p) (-J) t := by
    simp_rw [he]
    exact HasDerivAt.neg ((hasDerivAt_const_add_iff R).2 hJ)
  have hS := (Real.hasDerivAt_sqrt hD.ne').comp t hN
  have hP := HasDerivAt.const_mul (-M p) hS
  have ht : M p/(2*Real.sqrt (properJunctionNormSq (ambientMetricAffine g H t) Z p))*J =
      (-M p)*(1/(2*Real.sqrt (properJunctionNormSq (ambientMetricAffine g H t) Z p))*(-J)) := by
    ring
  change HasDerivAt _ (M p/(2*Real.sqrt (properJunctionNormSq (ambientMetricAffine g H t) Z p))*J) t
  rw [ht]
  exact hP

theorem properJunctionStress_unit_velocity (g : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (i j : Fin 4) (p : ℝ)
    (hD : 0 < properJunctionNormSq g Z p) :
    let ρ := Real.sqrt (properJunctionNormSq g Z p)
    properJunctionStressComponent g Z M i j p =
      ρ*M p*(properJunctionVelocity Z p i/ρ)*(properJunctionVelocity Z p j/ρ) := by
  dsimp only
  unfold properJunctionStressComponent
  field_simp [(Real.sqrt_pos.2 hD).ne'] <;> ring

theorem properJunctionStressComponent_contract (g H : StressSpacetime → StressCovariant)
    (Z : ℝ → StressSpacetime) (M : ℝ → ℝ) (p : ℝ) :
    (∑ i, ∑ j, properJunctionStressComponent g Z M i j p * H (Z p) i j) =
      (M p/Real.sqrt (properJunctionNormSq g Z p))*
        ambientStressPair (H (Z p)) (properJunctionVelocity Z p) (properJunctionVelocity Z p) := by
  let c := M p/Real.sqrt (properJunctionNormSq g Z p)
  let v := properJunctionVelocity Z p
  change (∑ i, ∑ j, c*v i*v j*H (Z p) i j) = c*(∑ i, ∑ j,H (Z p) i j*v i*v j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem properJunctionAction_variation (g H : StressSpacetime → StressCovariant)
    (hg : Continuous g) (hH : Continuous H) (Z : ℝ → StressSpacetime) (hZ : ContDiff ℝ 2 Z)
    (M : ℝ → ℝ) (hM : Continuous M) (S : Set ℝ) (hS : IsCompact S)
    (hD : ∀ p ∈ S, 0 < properJunctionNormSq g Z p) :
    HasDerivAt (fun t => properJunctionAction (ambientMetricAffine g H t) Z M S)
      ((properJunctionStressTest g H Z M S)/2) 0 := by
  let R := properJunctionNormSq g Z
  let J (p : ℝ) := ambientStressPair (H (Z p)) (properJunctionVelocity Z p) (properJunctionVelocity Z p)
  have hv : Continuous (properJunctionVelocity Z) :=
    (ContinuousLinearMap.apply ℝ StressSpacetime 1).continuous.comp (hZ.fderiv_right (m := 1) (by decide)).continuous
  have hR : Continuous R := (ambientStressPair_cont _ _ _ (hg.comp hZ.continuous) hv hv).neg
  have hJ : Continuous J := ambientStressPair_cont _ _ _ (hH.comp hZ.continuous) hv hv
  have hEq : (fun t => properJunctionAction (ambientMetricAffine g H t) Z M S) =
      fun t => ∫ p in S, (-M p)*Real.sqrt (R p-t*J p) := by
    funext t
    unfold properJunctionAction
    apply setIntegral_congr_fun hS.isClosed.measurableSet
    intro p _
    unfold properJunctionDensity
    have he : properJunctionNormSq (ambientMetricAffine g H t) Z p = R p-t*J p := by
      simp only [properJunctionNormSq,ambientStressPair_affine,R,J]
      ring
    rw [he]
  have hPair : ((properJunctionStressTest g H Z M S)/2) =
      ∫ p in S, M p/(2*Real.sqrt (R p))*J p := by
    rw [properJunctionStressTest,div_eq_mul_inv]
    simp only [integral_dirac]
    rw [mul_comm,← integral_const_mul]
    apply setIntegral_congr_fun hS.isClosed.measurableSet
    intro p _
    change (2:ℝ)⁻¹*(∑ i, ∑ j, properJunctionStressComponent g Z M i j p*H (Z p) i j) =
      M p/(2*Real.sqrt (R p))*J p
    rw [properJunctionStressComponent_contract]
    change (2:ℝ)⁻¹*(M p/Real.sqrt (R p)*J p) = M p/(2*Real.sqrt (R p))*J p
    ring
  rw [hEq,hPair]
  exact compactProperTimeAffine_integral_variation R J M hR hJ hM S hS hD

theorem ambientFiniteRibbonJunctionStress_variation {ι ξ : Type*} [Fintype ι] [Fintype ξ]
    (g H : StressSpacetime → StressCovariant) (hg : Continuous g) (hH : Continuous H)
    (hSym : ∀ x i j, H x i j = H x j i)
    (T κ : ι → ℝ) (X : ι → NullEmbedChart → StressSpacetime)
    (hX : ∀ i, ContDiff ℝ 2 (X i)) (U : ι → SmoothSU3 NullEmbedChart)
    (S : ι → Set NullEmbedChart) (hS : ∀ i, IsCompact (S i))
    (hD : ∀ i p, p ∈ S i → (ambientRibbonGamma (κ i) g (X i) (U i) p).det < 0)
    (Z : ξ → ℝ → StressSpacetime) (hZ : ∀ j, ContDiff ℝ 2 (Z j))
    (M : ξ → ℝ → ℝ) (hM : ∀ j, Continuous (M j))
    (K : ξ → Set ℝ) (hK : ∀ j, IsCompact (K j))
    (hTimelike : ∀ j p, p ∈ K j → 0 < properJunctionNormSq g (Z j) p) :
    HasDerivAt
      (fun s =>
        (∑ i, ambientRibbonActionAt (T i) (κ i) g H (X i) (U i) (S i) s)+
        (∑ j, properJunctionAction (ambientMetricAffine g H s) (Z j) (M j) (K j)))
      (((∑ i, ambientRibbonStressTest (T i) (κ i) g (X i) (U i) (S i) H)+
        (∑ j, properJunctionStressTest g H (Z j) (M j) (K j)))/2) 0 := by
  have hRibbon := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι))
    (fun i _ => ambientRibbonActionAt_variation_is_stress_pushforward
      (T i) (κ i) g H hg hH hSym (X i) (hX i) (U i) (S i) (hS i) (hD i))
  have hJunction := HasDerivAt.fun_sum (u := (Finset.univ : Finset ξ))
    (fun j _ => properJunctionAction_variation g H hg hH (Z j) (hZ j) (M j) (hM j)
      (K j) (hK j) (hTimelike j))
  simpa only [div_eq_mul_inv,add_mul,Finset.sum_mul] using HasDerivAt.fun_add hRibbon hJunction

theorem unloadedRibbonStress_nonzero (T : ℝ) (hT : T ≠ 0) (q : Sym2 ℝ) (hq : q.det < 0) :
    (ribbonSheetContravariantStress T q q).det ≠ 0 := by
  intro h
  have he := ribbonSheetContravariantStress_mixed_det T q q hq hq
  rw [h,zero_mul] at he
  exact (pow_ne_zero 2 hT) he.symm

#print axioms ribbonSheetContravariantStress_mixed_det
#print axioms ambientRibbonStressComponent_from_printed_sheet_stress
#print axioms properJunctionStress_is_pushforward
#print axioms properJunctionAction_variation
#print axioms ambientFiniteRibbonJunctionStress_variation

end SAQG.Foundation.WessZumino
