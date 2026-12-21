import Dynamics.RingS2Crossing
import Dynamics.RingSeamMeasuredWeights
import Dynamics.RingSeamCurvatureStationary

/-! Open strict minima for the same actual measured finite support
near a single mass, including small outgoing spectral weight. The
perturbation is stated intrinsically on the original loaded axial
gap law; it does not prescribe a varying spectral eigenbasis. -/
noncomputable section
open Set Filter MeasureTheory SAQG.Quantum
open scoped Topology
namespace SAQG.Full.Dynamics
universe u

theorem actual_measured_seam_strict_open_window (m δ : ℝ) (hm : 0 < m)
    (hδ : 0 < δ) (hmδ : δ ≤ m^2) :
    ∃ a₀ b₀ ε : ℝ, a₀ < b₀ ∧ 0 < ε ∧
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], ∀ (S : SpectralPort ι)
      (x a b d η : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hη : 0 ≤ η)
      (hg : ∀ i, δ ≤ S.mass i^2),
      d*(2/δ)+2*η ≤ ε →
      (axialGapMeasure S x a b).real {y | d < |y-m^2|} ≤ (a*b)*η →
      let P := loadedAxialHeat S x a b δ ha hb hδ hg
      let J := seamLogDensity P 1
      ∃ u ∈ Ioo a₀ b₀, deriv J u = 0 ∧ 0 < deriv (deriv J) u ∧
        ∀ v ∈ Icc a₀ b₀, v ≠ u → J u < J v := by
  obtain ⟨u₀,hstat,hcurv,_⟩ := RingS2.weak_seam_nondegenerate_strict_minimum m hm
  obtain ⟨a₀,b₀,ε,ha₀,hb₀,hε,hStable⟩ := seam_nondegenerate_local_persistence
    (kineticPairHeat m hm) 1 u₀ (δ/2) one_pos (by positivity) hstat hcurv
  refine ⟨a₀,b₀,ε,ha₀.trans hb₀,hε,?_⟩
  intro ι _ _ S x a b d η ha hb hd hη hg hsmall hmW P J
  let c := 1/(a*b)
  have hc : 0 < c := by unfold c; positivity
  let Q := seamHeatScale P c hc
  let K := seamLogDensity Q 1
  have hnear : seamHeatDistanceBound Q (kineticPairHeat m hm) (δ/2) ε := by
    have H := axialMeasuredHeat_nearMassWindow S x a b δ m d η ha hb hδ hm hmδ hd hη hg hmW
    intro t ht
    exact (H t ht).trans (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le)
  obtain ⟨u,hu,hzero,hpos,hmin⟩ := hStable Q hnear
  have hScale : K = fun u => c*J u := funext (fun u => seamLogDensity_scale P c 1 u hc)
  have hDJ : Differentiable ℝ J := fun u => (seamLogDensity_hasDeriv P 1 u one_pos).differentiableAt
  have hDDJ : Differentiable ℝ (deriv J) := fun u =>
    (seamLogDensity_hasSecondDeriv P 1 u one_pos).differentiableAt
  have hScale₁ : deriv K = fun u => c*deriv J u := by
    rw [hScale]
    exact funext (fun u => ((hDJ u).hasDerivAt.const_mul c).deriv)
  have hScale₂ : deriv (deriv K) = fun u => c*deriv (deriv J) u := by
    rw [hScale₁]
    exact funext (fun u => ((hDDJ u).hasDerivAt.const_mul c).deriv)
  refine ⟨u,hu,?_,?_,?_⟩
  · change deriv K u = 0 at hzero
    rw [hScale₁] at hzero
    exact (mul_eq_zero.1 hzero).resolve_left hc.ne'
  · change 0 < deriv (deriv K) u at hpos
    rw [hScale₂] at hpos
    exact pos_of_mul_pos_right hpos hc.le
  · intro w hw hn
    have ht : K u < K w := hmin w hw hn
    rw [hScale] at ht
    exact lt_of_mul_lt_mul_left ht hc.le

theorem exact_seam_log_recenter (P : PositiveRingHeat) (u₀ : ℝ) :
    let l₀ := Real.exp u₀
    deriv (seamLogDensity P l₀) 0 = deriv (seamLogDensity P 1) u₀ ∧
    deriv (deriv (seamLogDensity P l₀)) 0 = deriv (deriv (seamLogDensity P 1)) u₀ := by
  intro l₀
  have hl₀ : 0 < l₀ := Real.exp_pos _
  let D := seamLogDensity P 1
  let F := seamLogDensity P l₀
  have he : F = fun v => D (u₀+v) := by
    funext v
    unfold F D seamLogDensity seamLogLength l₀
    rw [Real.exp_add,one_mul]
  have hf (v : ℝ) : HasDerivAt F (deriv D (u₀+v)) v := by
    have H := ((seamLogDensity_hasDeriv P 1 (u₀+v) one_pos).differentiableAt.hasDerivAt).comp v
      ((hasDerivAt_id v).const_add u₀)
    rw [he]
    simpa only [D,Function.comp_def,id_eq,mul_one,one_mul] using H
  have hD : deriv F = fun v => deriv D (u₀+v) := funext fun v => (hf v).deriv
  have H := ((seamLogDensity_hasSecondDeriv P 1 (u₀+0) one_pos).differentiableAt.hasDerivAt).comp 0
    ((hasDerivAt_id (0:ℝ)).const_add u₀)
  refine ⟨by rw [hD]; simp only [D,add_zero],?_⟩
  change deriv (deriv F) 0 = deriv (deriv D) u₀
  rw [hD]
  simpa only [D,Function.comp_def,id_eq,mul_one,one_mul,add_zero] using H.deriv

theorem exact_open_point_fixedF_curvature (P : PositiveRingHeat) (M u₀ : ℝ) (hM : 0 < M)
    (hstat : deriv (seamLogDensity P 1) u₀ = 0)
    (hcurv : 0 < deriv (deriv (seamLogDensity P 1)) u₀) :
    let l₀ := Real.exp u₀
    let F := M*seamMeanDensity P l₀/(4*Real.pi)
    0 < deriv (deriv (fun u => fixedSeamPotential P (2*M) F (seamLogLength l₀ u))) 0 := by
  intro l₀ F
  obtain ⟨eh,hk⟩ := exact_seam_log_recenter P u₀
  have hl₀ : 0 < l₀ := Real.exp_pos _
  have hs₀ : deriv (seamLogDensity P l₀) 0 = 0 := eh.trans hstat
  have hc₀ : 0 < deriv (deriv (seamLogDensity P l₀)) 0 := by rw [hk]; exact hcurv
  have he := (seamLogDensity_hasSecondDeriv P l₀ 0 hl₀).deriv
  rw [show seamLogLength l₀ 0=l₀ by simp [seamLogLength]] at he
  rw [he] at hc₀
  have H := (fixedF_logPotential_stationary_curvature P M l₀ hl₀ hs₀).deriv
  change 0 < deriv (deriv (fun u => fixedSeamPotential P (2*M)
    (M*seamMeanDensity P l₀/(4*Real.pi)) (seamLogLength l₀ u))) 0
  rw [H]
  positivity

#print axioms actual_measured_seam_strict_open_window
#print axioms exact_seam_log_recenter
#print axioms exact_open_point_fixedF_curvature
end SAQG.Full.Dynamics
