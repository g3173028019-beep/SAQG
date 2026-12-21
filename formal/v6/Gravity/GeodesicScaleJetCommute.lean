import Gravity.GeodesicScaleTaylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace SAQG.Sections.Gravity.GeodesicScaleTaylor
open Set ContinuousLinearMap
open scoped ContDiff
noncomputable section

def directional (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  fderiv ℝ f z v

theorem directional_contDiff (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (m : ℕ∞ω)
    (h : ContDiff ℝ (m+1) f) : ContDiff ℝ m (directional v f) :=
  (h.fderiv_right le_rfl).clm_apply contDiff_const

theorem directional_comm (v w : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (h : ContDiff ℝ 2 f) :
    directional v (directional w f) = directional w (directional v f) := by
  funext z
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable (by norm_num) z
  have H (u : ℝ × ℝ) : fderiv ℝ (directional u f) z =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ f) z) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change (fderiv ℝ (directional w f) z) v = (fderiv ℝ (directional v f) z) w
  rw [H w,H v]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem deriv_slice_left (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) (a t : ℝ) :
    deriv (fun s => f (s,t)) a = directional (1,0) f (a,t) :=
  (((hf (a,t)).hasFDerivAt.comp a (hasFDerivAt_prodMk_left a t)).hasDerivAt).deriv

theorem deriv_slice_right (f : ℝ × ℝ → ℝ) (hf : Differentiable ℝ f) (a t : ℝ) :
    deriv (fun s => f (a,s)) t = directional (0,1) f (a,t) :=
  (((hf (a,t)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right a t)).hasDerivAt).deriv

theorem variationJet_succ (f : ℝ × ℝ → ℝ) (j : ℕ)
    (hf : ContDiff ℝ ((j:ℕ∞ω)+1) f) :
    variationJet f (j+1) = directional (0,1) (variationJet f j) := by
  have hJ : ContDiff ℝ 1 (variationJet f j) :=
    variationJet_contDiff f j 1 (by simpa only [add_comm] using hf)
  funext q
  unfold variationJet
  rw [iteratedDeriv_succ]
  exact deriv_slice_right (variationJet f j) (hJ.differentiable (by norm_num)) q.1 q.2

theorem scale_direction_comm_variationJet (f : ℝ × ℝ → ℝ) (j : ℕ)
    (hf : ContDiff ℝ ((j:ℕ∞ω)+1) f) :
    directional (1,0) (variationJet f j) = variationJet (directional (1,0) f) j := by
  induction j with
  | zero =>
    have hz (g : ℝ × ℝ → ℝ) : variationJet g 0 = g := by
      funext q
      unfold variationJet
      rw [iteratedDeriv_zero]
    rw [hz,hz]
  | succ j ih =>
    have hF : ContDiff ℝ ((j:ℕ∞ω)+1+1) f := by simpa only [Nat.cast_succ] using hf
    have h₀ : ContDiff ℝ ((j:ℕ∞ω)+1) f := hF.of_le (le_add_of_nonneg_right zero_le)
    have hd := directional_contDiff (1,0) f ((j:ℕ∞ω)+1) hF
    have h2 : (2:ℕ∞ω) + (j:ℕ∞ω) = (j:ℕ∞ω)+1+1 := by
      calc
        _ = (j:ℕ∞ω)+(1+1) := by norm_num [add_comm]
        _ = _ := by rw [add_assoc]
    have hj : ContDiff ℝ 2 (variationJet f j) :=
      variationJet_contDiff f j 2 (h2.symm ▸ hF)
    rw [variationJet_succ f j h₀, variationJet_succ (directional (1,0) f) j hd,
      directional_comm _ _ _ hj, ih h₀]

/-- The mixed Taylor estimate with the true derivatives of the value and
affine coefficient functions, not unrelated slice-wise linear coefficients. -/
theorem compact_affine_scale_Taylor (f : ℝ × ℝ → ℝ) (h : ContDiff ℝ 5 f)
    (A T : ℝ) (hA : 0≤A) (j : ℕ) (hj : j≤3) :
    ∃ M : ℝ, 0≤M ∧ ∀ a ∈ Icc (-A) A, ∀ t ∈ Icc (-T) T,
      |iteratedDeriv j (fun u => f (a,u)) t - iteratedDeriv j (fun u => f (0,u)) t -
        a*iteratedDeriv j (fun u => deriv (fun s => f (s,u)) 0) t|≤M*a^2/2 := by
  obtain ⟨M,hM,hB⟩ := compact_mixed_scale_Taylor f h A T hA j hj
  have hp : (j:ℕ∞ω)+1 ≤ 5 := by
    have hn : j+1≤5 := by omega
    exact_mod_cast hn
  have hF := h.of_le hp
  have hJ : ContDiff ℝ 1 (variationJet f j) :=
    variationJet_contDiff f j 1 (by simpa only [add_comm] using hF)
  have hJ' := hJ.differentiable (by norm_num)
  have hf' := h.differentiable (by norm_num)
  have hcoeff : (fun t => deriv (fun s => f (s,t)) 0) = fun t => directional (1,0) f (0,t) :=
    funext (deriv_slice_left f hf' 0)
  refine ⟨M,hM,?_⟩
  intro a ha t ht
  have hA' := hB a ha t ht
  rw [deriv_slice_left (variationJet f j) hJ' 0 t,
    scale_direction_comm_variationJet f j hF] at hA'
  rw [hcoeff]
  exact hA'

end
end SAQG.Sections.Gravity.GeodesicScaleTaylor

namespace SAQG.Sections.Gravity.GeodesicRescaled
open Set Filter GeodesicScaleTaylor
open scoped Topology ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A single affine-in-scale coefficient of the actual normalized edge energy.
Variation jets of its residual, not merely the residual at fixed parameter,
are O(a²) through order three on the given compact rectangle. -/
theorem UniformChart.normalized_mixed_affine_expansion (U : UniformChart (ℝ × ℝ) E)
    (X d : ℝ → E) (G : ℝ → E → EdgeMetric E) (M κ A T : ℝ) (hM : 0≤M) (hA : 0≤A)
    (j : ℕ) (hj : j≤3)
    (hs : ContDiff ℝ 5 U.scale) (hx : ContDiff ℝ 5 U.origin)
    (hd : ContDiff ℝ 5 U.direction) (hΓ : ContDiff ℝ 5 U.Γ) (hg : ContDiff ℝ 5 U.g)
    (hscale : ∀ t, ∀ᶠ a in 𝓝 (0:ℝ), U.scale (a,t)=a ∧ U.origin (a,t)=X t ∧
      U.direction (a,t)=d t ∧ ∀ x, U.g ((a,t),x)=G t x)
    (hgeo : ∀ t, ∀ᶠ a in 𝓝 (0:ℝ), ∃ H : MetricTubeBounds U (a,t), H.M≤M ∧ H.κ≤κ)
    (hG : ∀ t, ContDiff ℝ 1 (fun x => G t x (d t) (d t))) :
    let constant := fun t => G t (X t) (d t) (d t)
    let affine := fun t => (fderiv ℝ (fun x => G t x (d t) (d t)) (X t) (d t))/2
    ∃ C : ℝ, 0≤C ∧ ∀ a ∈ Icc (-A) A, ∀ t ∈ Icc (-T) T,
      |iteratedDeriv j (fun u => U.normalizedEnergy (a,u)) t - iteratedDeriv j constant t -
        a*iteratedDeriv j affine t|≤C*a^2/2 := by
  intro constant affine
  obtain ⟨C,hC,hB⟩ := compact_affine_scale_Taylor U.normalizedEnergy
    (U.normalizedEnergy_C5 hs hx hd hΓ hg) A T hA j hj
  have hzero : (fun t => U.normalizedEnergy (0,t)) = constant := by
    funext t
    obtain ⟨h0,hx0,hd0,hg0⟩ := mem_of_mem_nhds (hscale t)
    rw [U.normalizedEnergy_zero (0,t) h0, hx0, hd0, hg0]
  have hfirst : (fun t => deriv (fun a => U.normalizedEnergy (a,t)) 0) = affine := by
    funext t
    exact (U.affine_scale_derivative t (X t) (d t) (G t) M κ hM
      (hscale t) (hgeo t) (hG t)).deriv
  exact ⟨C,hC, by simpa only [hzero,hfirst] using hB⟩

end
end SAQG.Sections.Gravity.GeodesicRescaled
