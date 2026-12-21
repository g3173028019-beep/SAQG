import Dynamics.Section16PoleFullDensity
import Release.MeasuredTimelike

/-! The original collective four-trace weight is the pointwise retarded
lower-lip discontinuity of the very same positive physical oscillator law.
In particular this is not just a proposed density related to a Euclidean
formula. No real-principal-value or global analytic-lip premise is added. -/
namespace SAQG.Full.Dynamics.Section16PhysicalLowerLip
open Set Filter MeasureTheory SAQG.Quantum
open Section16PoleOnset Section16PoleMeasure Section16PoleTail Section16PoleFullDensity
open SAQG.Release.MeasuredTimelike
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 950000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def traceCut (S : SpectralPort ι) (M x a b : ℝ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b)
    (s : ℝ) : ℝ := if 0<s then poleTraceDensity S M x a b hx ha hb s else 0

theorem traceCut_continuous (S : SpectralPort ι) (M x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    Continuous (traceCut S M x a b hx ha hb) := by
  apply continuous_iff_continuousAt.2
  intro s
  by_cases hs : 0<s
  · have hC : ContinuousAt (poleTraceDensity S M x a b hx ha hb) s := by
      have H (y : ℝ) : ContinuousAt (fun t=>phi t y) s := by
        unfold phi
        have A : ContinuousAt (fun t : ℝ=>max (1-4*y/t) 0) s := by
          exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id hs.ne')).sup continuousAt_const
        exact ((continuousAt_id.pow 2).div_const _).mul (A.rpow_const (Or.inr (by norm_num)))
      have hsum (c : ℝ) (hc : 0≤c) (u : Finset ι) :
          ContinuousAt (fun t=>∑ j ∈ u, phi t ((loadedPort S c hc).mass j)) s := by
        classical
        induction u using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using (show ContinuousAt (fun _ : ℝ => (0:ℝ)) s from continuousAt_const)
        | @insert j u hj ih =>
          simp only [Finset.sum_insert hj]
          exact (H ((loadedPort S c hc).mass j)).add ih
      have hW (c : ℝ) (hc : 0≤c) : ContinuousAt (traceWeight S c hc) s :=
        hsum c hc Finset.univ
      unfold poleTraceDensity
      exact continuousAt_const.mul ((((hW _ (by positivity)).add (hW x hx)).sub
        (hW _ (by positivity))).sub (hW _ (by positivity)))
    have hE : ∀ᶠ y : ℝ in 𝓝 s, poleTraceDensity S M x a b hx ha hb y =
        traceCut S M x a b hx ha hb y := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      exact (ite_eq_left (mem_Ioi.1 hy)).symm
    exact hC.congr hE
  · have hD : s<4*δ := by linarith
    have hE : ∀ᶠ y : ℝ in 𝓝 s, (fun _ : ℝ=>(0:ℝ)) y=traceCut S M x a b hx ha hb y := by
      filter_upwards [Iio_mem_nhds hD] with y hy
      by_cases hY : 0<y
      · rw [traceCut,ite_eq_left hY,
          actual_pole_exact_normalized_absorption S M x a b δ y hx ha hb hd.le hY hg]
        have I : (∫ t, absorptionFactor y t ∂axialGapMeasure S x a b)=0 := by
          rw [←show (∫ _ : ℝ, (0:ℝ) ∂axialGapMeasure S x a b)=0 from integral_zero ℝ ℝ]
          apply integral_congr_ae
          filter_upwards [axialGapMeasure_gap S x a b δ hg] with t ht
          exact ite_eq_right (show ¬4*t<y from by linarith [mem_Iio.1 hy])
        rw [I,mul_zero]
      · exact (ite_eq_right hY).symm
    exact continuousAt_const.congr hE

theorem traceCut_bounded (S : SpectralPort ι) (M x a b δ : ℝ)
    (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hd : 0<δ) (hg : ∀ i, δ≤S.mass i^2) :
    ∃ B : ℝ, ∀ s, |traceCut S M x a b hx ha hb s|≤B := by
  let ρ := poleTraceDensity S M x a b hx ha hb
  let L := M*a*b/(8*Real.pi)
  have H : Tendsto ρ atTop (𝓝 L) := actual_pole_absorption_tail S M x a b δ hx ha hb hd.le hg
  obtain ⟨C,hC⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 H) 1 (by norm_num))
  let T := max 1 C
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    (traceCut_continuous S M x a b δ hx ha hb hd hg).continuousOn
  refine ⟨max (max 0 B) (1+|L|),?_⟩
  intro s
  by_cases hs : 0<s
  · by_cases ht : s≤T
    · have HB : |traceCut S M x a b hx ha hb s|≤B := by
        simpa only [Real.norm_eq_abs] using hB s ⟨hs.le,ht⟩
      exact (HB.trans (le_max_right 0 B)).trans (le_max_left _ _)
    · have E := hC s ((le_max_right _ _).trans (le_of_not_ge ht))
      rw [Real.dist_eq] at E
      rw [traceCut,ite_eq_left hs]
      calc
        |ρ s| ≤ |ρ s-L|+|L| := by simpa only [sub_add_cancel] using abs_add_le (ρ s-L) L
        _ ≤ 1+|L| := by gcongr
        _ ≤ _ := le_max_right _ _
  · rw [traceCut,ite_eq_right hs,abs_zero]
    exact (le_max_left 0 B).trans (le_max_left _ _)

/-- Pointwise at each s>0, including every physical branch threshold.
The sign is for actual K(-s-iε) with ε tending to zero from above. -/
theorem actual_collective_retarded_absorption (S : SpectralPort ι) (M δ x a b s : ℝ)
    (hM : 0≤M) (hd : 0<δ) (hx : 0≤x) (ha : 0≤a) (hb : 0≤b) (hs : 0<s)
    (hg : ∀ i, δ≤S.mass i^2) :
    let P := actualPoleMeasure S x a b δ hd hg
    Tendsto (fun ε : ℝ=>-2*(clampedComplex P M (SAQG.Release.Boundary.denominator s ε 0)).im)
      (𝓝[>] (0:ℝ)) (𝓝 (poleTraceDensity S M x a b hx ha hb s)) := by
  intro P
  let ρ := traceCut S M x a b hx ha hb
  let R := literalAbsorptionDensity S M x a b hx ha hb
  let C := M/(32*Real.pi^2)
  have hC : 0≤C := by unfold C; positivity
  have hρ := traceCut_continuous S M x a b δ hx ha hb hd hg
  have hRm : Measurable R := by
    unfold R literalAbsorptionDensity
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    unfold poleTraceDensity traceWeight phi
    fun_prop
  obtain ⟨B,hB⟩ := traceCut_bounded S M x a b δ hx ha hb hd hg
  have hE : ρ s=poleTraceDensity S M x a b hx ha hb s := ite_eq_left hs
  have H := SAQG.Release.Boundary.poisson_tendsto ρ s B hB hρ.measurable hρ.continuousAt
  have HP := (tendsto_const_nhds (x:=1/Real.pi)).mul H
  rw [show 1/Real.pi*(Real.pi*ρ s)=poleTraceDensity S M x a b hx ha hb s from by
    rw [hE]; field_simp [Real.pi_ne_zero]] at HP
  refine HP.congr' ?_
  filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin] with ε hε
  rw [clamped_lip_im_exact P M s ε hε]
  have hdens : ENNReal.ofReal C • P.mu=volume.withDensity R :=
    actual_pole_density_as_rho_over_frequency S M δ x a b hM hd hx ha hb hg
  let k := fun y : ℝ=>y^2*SAQG.Release.Boundary.poisson s ε y
  have I : C*(∫ y, k y ∂P.mu)= ∫ y, (R y).toReal • k y := by
    calc
      _ = ∫ y, k y ∂(ENNReal.ofReal C • P.mu) := by
        rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hC]
      _ = _ := by
        rw [hdens,integral_withDensity_eq_integral_toReal_smul hRm (ae_of_all _ fun y=>by
          unfold R literalAbsorptionDensity
          split <;> simp)]
  have hI : (∫ y, (R y).toReal • k y) =
      (1/(2*Real.pi))*(∫ y : ℝ, ρ y*SAQG.Release.Boundary.poisson s ε y) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y=> ?_
    by_cases hy : 0<y
    · have hn := actual_pole_absorption_nonneg S M x a b δ y hM hx ha hb hd.le hy hg
      unfold R literalAbsorptionDensity ρ traceCut k
      simp only [hy,ite_true,smul_eq_mul]
      rw [ENNReal.toReal_ofReal (div_nonneg hn (by positivity))]
      field_simp [hy.ne',Real.pi_ne_zero]
    · simp [R,literalAbsorptionDensity,ρ,traceCut,hy]
  change 1/Real.pi*(∫ y, ρ y*SAQG.Release.Boundary.poisson s ε y) = 2*C*(∫ y, k y ∂P.mu)
  rw [show 2*C*(∫ y, k y ∂P.mu)=2*(C*(∫ y, k y ∂P.mu)) from by ring,I,hI]
  ring

#print axioms traceCut_continuous
#print axioms traceCut_bounded
#print axioms actual_collective_retarded_absorption
end
end SAQG.Full.Dynamics.Section16PhysicalLowerLip
