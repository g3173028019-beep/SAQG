import Dynamics.MovingShearSpecimen
import Dynamics.MovingShearFirstOptical
import Dynamics.Section16Reciprocal

/-! §30.3 Eq. (pw:test): literal order-one contrast on one genuine
two-mass body, with zero compliance absorption at that frequency. -/
namespace SAQG.Full.Dynamics.MovingShearSpecimenOptical
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LoadedBranches
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Full.Dynamics.LowestLoadedChart
open SAQG.Full.Dynamics.LowestLoadedRatio
open SAQG.Full.Dynamics.MovingShearCentred SAQG.Full.Dynamics.MovingShearGapChart
open SAQG.Full.Dynamics.MovingShearBeta SAQG.Full.Dynamics.MovingShearSpecimen
open SAQG.Full.Dynamics.MovingShearFirstOptical SAQG.Full.Dynamics.Section16PoleOnset
open SAQG.Full.Dynamics.Section16Reciprocal SAQG.Release.MeasuredFirstBranch
open SAQG.Release.Threshold SAQG.Release.FirstBandProfile MeasureTheory Set
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1200000

private theorem specimen_baseline (S : SpectralPort (Fin 2)) (m Δ : ℝ) (hΔ : 0<Δ)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2)
    (hd : Function.Injective (baseGap S)) :
    let B := actualSpecimenFirstTwo S m Δ hΔ hS
    let j₀ := firstIndex S 0 le_rfl
    let j₁ := secondIndex S B 0 le_rfl
    lowest S 0=m^2 ∧ (loadedPort S 0 le_rfl).mass j₁=m^2+Δ ∧
    (loadedPort S 0 le_rfl).p j₀=1/2 ∧ (loadedPort S 0 le_rfl).p j₁=1/2 ∧
    Finset.univ.erase j₀ = {j₁} := by
  intro B j₀ j₁
  let e := zeroLabels S hd
  have hw : ∀ i, 0<S.w i := by
    intro i
    fin_cases i
    · change 0<S.w 0; rw [hw0]; norm_num
    · change 0<S.w 1; rw [hw1]; norm_num
  have hM0 : baseGap S 0=m^2 := by rw [baseGap,hS]; simp [specimenMass]
  have hM1 : baseGap S 1=m^2+Δ := by
    rw [baseGap,hS]; simp [specimenMass,Real.sq_sqrt (by positivity : 0≤m^2+Δ)]
  have hFirst : lowest S 0=m^2 := (zero_load_first S B).trans hM0
  have hE0 : j₀=e 0 := by
    apply intercept_distinct S 0 le_rfl hw hd
    change (loadedPort S 0 le_rfl).mass (firstIndex S 0 le_rfl)=_
    rw [← lowest_eq S 0 le_rfl,hFirst,labelled_zero_mass S hd,hM0]
  have hE1 : j₁=e 1 := by
    obtain ⟨i,hi⟩ := e.surjective j₁
    fin_cases i
    · exact False.elim ((secondIndex_spec S B 0 le_rfl).1 (hi.symm.trans hE0.symm))
    · exact hi.symm
  have hProjector (i : Fin 2) : (loadedPort S 0 le_rfl).p (e i)=S.w i := by
    have H := LoadedBranchChart.projector_zero S hw hd i
    rw [projector_eq S hw hd i le_rfl,physicalLabels,dite_eq_right (lt_irrefl _)] at H
    exact H
  refine ⟨hFirst,by rw [hE1,labelled_zero_mass S hd,hM1],
    by rw [hE0,hProjector,hw0],by rw [hE1,hProjector,hw1],?_⟩
  rw [hE0,hE1]
  ext i
  obtain ⟨i,rfl⟩ := e.surjective i
  fin_cases i <;> simp [Equiv.apply_eq_iff_eq]

theorem original_specimen_ratio_factor (S : SpectralPort (Fin 2)) (m Δ : ℝ) (hΔ : 0<Δ)
    (hS : ∀ i, S.mass i=specimenMass m Δ i) (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2)
    (hd : Function.Injective (baseGap S)) (h : ℝ) (hh : 0<h) (hu : h<Δ) :
    centredRatio S (actualSpecimenFirstTwo S m Δ hΔ hS) 0 le_rfl h = specimenFactor (h/Δ) := by
  let B := actualSpecimenFirstTwo S m Δ hΔ hS
  obtain ⟨h₀,h₁,hp₀,hp₁,he⟩ := specimen_baseline S m Δ hΔ hS hw0 hw1 hd
  have hw : ∀ i, 0<S.w i := by
    intro i; fin_cases i
    · change 0<S.w 0; rw [hw0]; norm_num
    · change 0<S.w 1; rw [hw1]; norm_num
  have hW : chartWeight S B 0=1/2 := (chartWeight_eq S B 0 le_rfl hw hd).trans hp₀
  have hR : higherReturn S 0 le_rfl h=(1/2)/(Δ-h) := by
    unfold higherReturn
    rw [he,Finset.sum_singleton,h₁,hp₁,h₀]
    ring
  have hQ : higherReturnSlope S 0 le_rfl h=(1/2)/(Δ-h)^2 := by
    unfold higherReturnSlope
    rw [he,Finset.sum_singleton,h₁,hp₁,h₀]
    ring
  change centredRatio S B 0 le_rfl h=_
  rw [centredRatio,hW,hR,hQ,specimenFactor]
  have hD : 0<Δ-h := sub_pos.mpr hu
  let D := (Δ-h)^2+h^2
  have hDp : 0<D := add_pos_of_pos_of_nonneg (sq_pos_of_pos hD) (sq_nonneg _)
  have hN : (1/2:ℝ)-h*((1/2:ℝ)/(Δ-h)) = (Δ-2*h)/(2*(Δ-h)) := by
    field_simp [hD.ne']; ring
  have hDen : (1/2:ℝ)+h^2*((1/2:ℝ)/(Δ-h)^2) = D/(2*(Δ-h)^2) := by
    unfold D
    field_simp [hD.ne']
  have hRDen : 1-(2:ℝ)*(h/Δ)+2*(h/Δ)^2=D/Δ^2 := by
    unfold D
    field_simp [hΔ.ne']
    ring
  rw [hN,hDen,hRDen]
  field_simp [hΔ.ne', hD.ne', hDp.ne']
  unfold D
  ring

theorem original_specimen_operating_thresholds (S : SpectralPort (Fin 2))
    (m Δ : ℝ) (hm : 0<m) (hΔ : 0<Δ) (hS : ∀ i, S.mass i=specimenMass m Δ i)
    (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2) (hd : Function.Injective (baseGap S)) :
    let B := actualSpecimenFirstTwo S m Δ hΔ hS
    let s := 4*m^2+Δ
    s ∈ Ioo (edge S 0) (window S B 0 Δ Δ le_rfl) ∧
      ∀ c : ℝ, 0≤c → (4*lowest S c<s ↔ c<3*Δ/4) := by
  intro B s
  obtain ⟨h₀,h₁,_,_,_⟩ := specimen_baseline S m Δ hΔ hS hw0 hw1 hd
  have hw : ∀ i, 0<S.w i := by
    intro i; fin_cases i
    · change 0<S.w 0; rw [hw0]; norm_num
    · change 0<S.w 1; rw [hw1]; norm_num
  have hc : 0 ≤ 3*Δ/4 := by positivity
  have H := (original_specimen_lowest_eigenvalue S m Δ (3*Δ/4) hΔ hc hS hw0 hw1 hd).1
  have hs : Real.sqrt (Δ^2+(3*Δ/4)^2)=5*Δ/4 := by
    rw [show Δ^2+(3*Δ/4)^2=(5*Δ/4)^2 by ring,Real.sqrt_sq_eq_abs,
      abs_of_pos (by positivity)]
  rw [hs] at H
  have he : edge S (3*Δ/4)=s := by unfold edge s; linarith
  have hMono := lowest_strictMonoOn S B hw hd
  have hLess : s<edge S Δ := by
    rw [← he]
    unfold edge
    exact mul_lt_mul_of_pos_left (hMono hc hΔ.le (by linarith)) (by norm_num)
  have hMix : s < (Real.sqrt (lowest S 0)+
      Real.sqrt ((loadedPort S 0 le_rfl).mass (secondIndex S B 0 le_rfl)))^2 := by
    rw [h₀,h₁,Real.sqrt_sq_eq_abs,abs_of_pos hm]
    have h := Real.sqrt_lt_sqrt (show 0≤m^2 by positivity) (lt_add_of_pos_right _ hΔ)
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hm] at h
    have H₂ := Real.sq_sqrt (show 0≤m^2+Δ by positivity)
    unfold s
    nlinarith [mul_pos hm (sub_pos.mpr h)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold edge s; rw [h₀]; linarith
  · unfold window; rw [min_self,zero_add]; exact lt_min hLess hMix
  · intro c hc'
    rw [← he,edge]
    constructor
    · intro h
      by_contra! hn
      have hp := lowest_monotone S hc hn
      linarith
    · intro h
      exact mul_lt_mul_of_pos_left (hMono hc' hc h) (by norm_num)

theorem original_specimen_same_body_three_way_test (S : SpectralPort (Fin 2))
    (M m Δ : ℝ) (hM : 0<M) (hm : 0<m) (hΔ : 0<Δ) (hWidth : Δ<2*m^2)
    (hS : ∀ i, S.mass i=specimenMass m Δ i)
    (hw0 : S.w 0=1/2) (hw1 : S.w 1=1/2) (hd : Function.Injective (baseGap S)) :
    ∃ hg : ∀ i, m^2≤S.mass i^2,
      let Q := mixedExposureShearMeasure S 0 Δ Δ (m^2) le_rfl (by positivity) hg
      let B := actualSpecimenFirstTwo S m Δ hΔ hS
      let lo := edge S 0
      let hi := window S B 0 Δ Δ le_rfl
      let R := fun h => regularRatio S B.first (lowest S 0+h) (lowest S 0)
      let p := (Ioo lo hi).piecewise (density R lo) (spectralDensity Q)
      let s := 4*m^2+Δ
      let ratio := clampedPairAbsorption p M s/poleTraceDensity S M 0 Δ Δ le_rfl hΔ.le hΔ.le s
      p =ᵐ[volume] spectralDensity Q ∧
      (∫ r, ∫ y, lowerLipStrength s (y+0+r.1+r.2)
          ∂(guideCDF S.dynamics (m^2) (by positivity) (S.dynamics_gap (m^2) hg)).measure
          ∂exposureMeasure Δ Δ)=0 ∧ 17/25<ratio ∧ ratio<4/5 := by
  have hg (i : Fin 2) : m^2≤S.mass i^2 := by
    fin_cases i <;> rw [hS] <;> simp [specimenMass,Real.sq_sqrt (by positivity : 0≤m^2+Δ),hΔ.le]
  have hw : ∀ i, 0<S.w i := by
    intro i; fin_cases i
    · change 0<S.w 0; rw [hw0]; norm_num
    · change 0<S.w 1; rw [hw1]; norm_num
  let B := actualSpecimenFirstTwo S m Δ hΔ hS
  let s := 4*m^2+Δ
  have hs := (original_specimen_operating_thresholds S m Δ hm hΔ hS hw0 hw1 hd).1
  obtain ⟨hp,hRatio⟩ := original_physical_optical_ratio S B M 0 Δ Δ (m^2) hM
    le_rfl hΔ hΔ (by positivity) hg hw hd
  have hZero := compliance_no_absorption_below_its_edge S 0 Δ Δ (m^2) s (by positivity) hg
    (by simpa [s] using (original_specimen_compliance_closed S m Δ hm hΔ hWidth hS hw0 hw1).2.le)
  have hform := hRatio s hs
  have hFirst := (specimen_baseline S m Δ hΔ hS hw0 hw1 hd).1
  have hD : s-edge S 0=Δ := by unfold edge s; rw [hFirst]; ring
  rw [hD] at hform
  have hintegral :
      (∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*centredRatio S B 0 le_rfl (Δ*ξ/4)) =
        (∫ ξ in Ioo (0:ℝ) 1, betaWeight ξ*specimenFactor (ξ/4)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro ξ hξ
    have hh : 0<Δ*ξ/4 := div_pos (mul_pos hΔ hξ.1) (by norm_num)
    have hu : Δ*ξ/4<Δ := by linarith [mul_lt_mul_of_pos_left hξ.2 hΔ]
    have he : (Δ*ξ/4)/Δ=ξ/4 := by field_simp [hΔ.ne']
    change betaWeight ξ*centredRatio S B 0 le_rfl (Δ*ξ/4)=betaWeight ξ*specimenFactor (ξ/4)
    have hEq := original_specimen_ratio_factor S m Δ hΔ hS hw0 hw1 hd _ hh hu
    change centredRatio S B 0 le_rfl (Δ*ξ/4)=_ at hEq
    rw [hEq,he]
  rw [hintegral] at hform
  exact ⟨hg,hp,hZero,hform ▸ original_specimen_strict_beta_contrast.1,
    hform ▸ original_specimen_strict_beta_contrast.2⟩

#print axioms original_specimen_ratio_factor
#print axioms original_specimen_operating_thresholds
#print axioms original_specimen_same_body_three_way_test
end
end SAQG.Full.Dynamics.MovingShearSpecimenOptical
