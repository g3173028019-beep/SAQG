import Dynamics.RingSeamDensityPerturbation
import Dynamics.RingS2Crossing
import Dynamics.RingWeakSign

/-! The same original first-harmonic mismatch survives on an open
measured one-mass neighborhood, at the selected nondegenerate strict
minimum. No phase or moving load law is supplied as a premise. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 1400000
universe u

theorem original_quartet_first_harmonic_persists_in_mass_window
    (m δ : ℝ) (hm : 0 < m) (hδ : 0 < δ) (hmδ : δ ≤ m^2) :
    ∃ a₀ b₀ ε : ℝ, a₀ < b₀ ∧ 0 < ε ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (S : SpectralPort ι)
      (M x a b d η ρ : ℝ) (hM : 0 < M) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
      (hd : 0 ≤ d) (hη : 0 ≤ η) (hρ : 0 < ρ) (hg : ∀ i, δ ≤ S.mass i^2),
      d*(2/δ)+2*η ≤ ε →
      (axialGapMeasure S x a b).real {y | d < |y-m^2|} ≤ (a*b)*η →
      let P := loadedAxialHeat S x a b δ ha hb hδ hg
      let J := seamLogDensity P 1
      ∃ v ∈ Ioo a₀ b₀, deriv J v = 0 ∧ 0 < deriv (deriv J) v ∧
        (∀ w ∈ Icc a₀ b₀, w ≠ v → J v < J w) ∧
        let l := Real.exp v
        let Ft := M/(4*Real.pi)*seamAxialTension P l
        let Fn := M/(4*Real.pi)*originalQuartetNullDensity S x a b l
        rigidQuartetNullExtension S M x a b l 0 = 0 ∧
        HasDerivAt (rigidQuartetNullExtension S M x a b l) Fn 0 ∧
        Ft < Fn ∧
        HasDerivWithinAt (rigidQuartetUniformKernel S M x a b l) Ft (Ici 0) 0 ∧
        occupiedRingTurnReadout M l ρ (seamMeanDensity P l) = Ft := by
  let P₀ := kineticPairHeat m hm
  obtain ⟨u₀,hstat,hcurv,hweak⟩ := RingS2.weak_seam_nondegenerate_strict_minimum m hm
  obtain ⟨a₀,b₀,ε₀,ha₀,hb₀,hε₀,hStable⟩ :=
    seam_nondegenerate_local_persistence P₀ 1 u₀ (δ/2) one_pos (by positivity) hstat hcurv
  let L := Real.exp a₀
  have hL : 0 < L := Real.exp_pos _
  have hl₀ : L/2 < Real.exp u₀ := (half_lt_self hL).trans (Real.exp_lt_exp.2 ha₀)
  let D := ringNullWindowConstant δ L hδ
  let E := ringInfiniteWindowConstant δ
  have hD : 0 ≤ D := ringNullWindowConstant_nonneg _ _ _
  have hE : 0 ≤ E := by unfold E ringInfiniteWindowConstant; positivity
  let margin := infiniteRingDensity P₀ - seamLogDensity P₀ 1 u₀
  obtain ⟨l₁,hl₁,_,hbelow⟩ := weakQuartet_global_minimum m hm
  have hweak_le : seamLogDensity P₀ 1 u₀ ≤ seamLogDensity P₀ 1 (Real.log l₁) := by
    by_cases h : Real.log l₁=u₀
    · rw [h]
    · exact (hweak _ h).le
  have hmarg : 0 < margin := by
    apply sub_pos.mpr
    apply hweak_le.trans_lt
    simpa only [seamLogDensity,seamLogLength,one_mul,Real.exp_log hl₁] using hbelow
  let K := 2*D+E
  have hK : 0 ≤ K := by unfold K; positivity
  let ε := min ε₀ (margin/(2*(1+K)))
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  refine ⟨a₀,b₀,ε,ha₀.trans hb₀,hε,?_⟩
  intro ι _ _ S M x a b d η ρ hM hx ha hb hd hη hρ hg hsmall hW P J
  let e := d*(2/δ)+2*η
  have he : 0 ≤ e := by unfold e; positivity
  have heε₀ : e ≤ ε₀ := hsmall.trans (min_le_left _ _)
  have heK : e*K < margin := by
    have h1 : e* (2*(1+K)) ≤ margin :=
      (le_div_iff₀ (by positivity : 0 < 2*(1+K))).1 (hsmall.trans (min_le_right _ _))
    nlinarith only [h1,hmarg,he,hK,mul_nonneg he hK]
  let c := 1/(a*b)
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c*(a*b)=1 := by unfold c; field_simp [ha.ne',hb.ne']
  let Q := seamHeatScale P c hc
  let U := seamLogDensity Q 1
  have hnear : seamHeatDistanceBound Q P₀ (δ/2) e :=
    axialMeasuredHeat_nearMassWindow S x a b δ m d η ha hb hδ hm hmδ hd hη hg hW
  have hnear₀ : seamHeatDistanceBound Q P₀ (δ/2) ε₀ := by
    intro t ht
    exact (hnear t ht).trans (mul_le_mul_of_nonneg_right heε₀ (Real.exp_pos _).le)
  obtain ⟨v,hv,hzero,hpos,hmin⟩ := hStable Q hnear₀
  let l := Real.exp v
  have hl : 0 < l := Real.exp_pos _
  have hLl : L/2 < l := (half_lt_self hL).trans (Real.exp_lt_exp.2 hv.1)
  have hScale : U = fun y => c*J y := funext (fun y => seamLogDensity_scale P c 1 y hc)
  have hDJ : Differentiable ℝ J := fun y => (seamLogDensity_hasDeriv P 1 y one_pos).differentiableAt
  have hDDJ : Differentiable ℝ (deriv J) := fun y =>
    (seamLogDensity_hasSecondDeriv P 1 y one_pos).differentiableAt
  have hScale₁ : deriv U = fun y => c*deriv J y := by
    rw [hScale]
    exact funext (fun y => ((hDJ y).hasDerivAt.const_mul c).deriv)
  have hScale₂ : deriv (deriv U) = fun y => c*deriv (deriv J) y := by
    rw [hScale₁]
    exact funext (fun y => ((hDDJ y).hasDerivAt.const_mul c).deriv)
  have hJzero : deriv J v = 0 := by
    rw [hScale₁] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hc.ne'
  have hJpos : 0 < deriv (deriv J) v := by
    rw [hScale₂] at hpos
    exact pos_of_mul_pos_right hpos hc.le
  have hJmin (w : ℝ) (hw : w ∈ Icc a₀ b₀) (hne : w ≠ v) : J v < J w := by
    have H : U v < U w := hmin w hw hne
    rw [hScale] at H
    exact lt_of_mul_lt_mul_left H hc.le
  have hUtest : U v ≤ U u₀ := by
    by_cases hu : u₀=v
    · rw [hu]
    · exact (hmin u₀ ⟨ha₀.le,hb₀.le⟩ hu).le
  have hcloseJ := seamMeanDensity_perturbation Q P₀ δ e L (Real.exp u₀)
    hδ he hL hl₀ hnear
  have hCloseJ' : U v ≤ seamLogDensity P₀ 1 u₀+e*D := by
    rw [Real.norm_eq_abs] at hcloseJ
    have H := (abs_le.mp hcloseJ).2
    have hL₁ : U u₀ = seamMeanDensity Q (Real.exp u₀) := by
      unfold U seamLogDensity seamLogLength
      rw [one_mul]
    have hL₂ : seamLogDensity P₀ 1 u₀ = seamMeanDensity P₀ (Real.exp u₀) := by
      unfold seamLogDensity seamLogLength
      rw [one_mul]
    rw [← hL₁,← hL₂,show ringNullWindowConstant δ L hδ = D from rfl] at H
    linarith only [hUtest,H]
  have hcloseI := infiniteRingDensity_perturbation Q P₀ δ e hδ hnear
  have hIQ : infiniteRingDensity Q = c*infiniteRingDensity P := by
    unfold infiniteRingDensity Q seamHeatScale
    simp only [integral_const_mul]
    ring
  have hlow (θ : ℝ) (hθ : θ=0 ∨ θ=Real.pi) :
      infiniteRingDensity P₀ - e*E - e*D ≤ c*originalPhysicalNullDensity S x a b θ l 1 := by
    have H : ‖originalPhysicalNullDensity S x a b θ l 1-infiniteRingDensity P‖ ≤ (a*b)*e*D :=
      original_null_density_window S x a b θ l δ (m^2) d η L 1
        ha hb hδ hmδ hd hη hL hLl hg hθ one_ne_zero hW
    rw [Real.norm_eq_abs] at H hcloseI
    have HH : c*(-((a*b)*e*D)) ≤ c*(originalPhysicalNullDensity S x a b θ l 1-infiniteRingDensity P) :=
      mul_le_mul_of_nonneg_left (abs_le.mp H).1 hc.le
    have hA : c*(-((a*b)*e*D)) = -(e*D) := by
      calc
        _ = -(c*(a*b)*e*D) := by ring
        _ = _ := by rw [hc₁,one_mul]
    rw [mul_sub,← hIQ,hA] at HH
    have HI := (abs_le.mp hcloseI).1
    rw [show ringInfiniteWindowConstant δ = E from rfl] at HI
    linarith only [HI,HH]
  have hNlt : seamMeanDensity P l < originalQuartetNullDensity S x a b l := by
    apply lt_of_mul_lt_mul_left _ hc.le
    have hEq : c*seamMeanDensity P l = U v := by
      rw [hScale]
      simp only [J,l,seamLogDensity,seamLogLength,one_mul]
    rw [hEq]
    unfold originalQuartetNullDensity
    have h0 := hlow 0 (.inl rfl)
    have hp := hlow Real.pi (.inr rfl)
    unfold K at heK
    change e*(2*D+E) < infiniteRingDensity P₀ - seamLogDensity P₀ 1 u₀ at heK
    rw [show e*(2*D+E) = 2*(e*D)+e*E by ring] at heK
    rw [show c*((originalPhysicalNullDensity S x a b 0 l 1+
        3*originalPhysicalNullDensity S x a b Real.pi l 1)/4) =
      (c*originalPhysicalNullDensity S x a b 0 l 1+
        3*(c*originalPhysicalNullDensity S x a b Real.pi l 1))/4 by ring]
    linarith only [hCloseJ',heK,h0,hp]
  have hT : seamAxialTension P l = seamMeanDensity P l := seamAxialTension_eq_of_log_stationary P v hJzero
  have ht := original_quartet_uniform_hasDerivWithinAt S M x a b l δ hx ha hb hδ hl hg
  refine ⟨v,hv,hJzero,hJpos,hJmin,?_,original_quartet_null_hasDerivAt S M x a b l δ hδ hl hg,?_,?_,?_⟩
  · simp [rigidQuartetNullExtension]
  · rw [hT]
    exact mul_lt_mul_of_pos_left hNlt (by positivity)
  · rw [hT]
    exact ht
  · rw [occupiedRingTurn_normalized M l ρ _ hl hρ,hT]

#print axioms original_quartet_first_harmonic_persists_in_mass_window
end SAQG.Full.Dynamics
