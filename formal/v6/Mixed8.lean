import Gravity.Section08ActualNormalizedGlobalVariations

/-! §8, lines 2221–2239. Mixed derivatives on a fixed smooth chart.
The mesh can have an arbitrary initial segment. Polarization requires
the three histories to be restrictions of the SAME two-parameter family.
We retain the acceleration term when the measured coframe varies. -/

open Filter Set
open scoped Topology ContDiff
noncomputable section
namespace SAQG.Sections.Gravity.ReggeInterpolation.Mixed8

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def ray (p u : E) (t : ℝ) := p + t • u

theorem ray_deriv (p u : E) (t : ℝ) : HasDerivAt (ray p u) u t := by
  unfold ray
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const u).const_add p)

@[simp] theorem ray_zero (p u : E) : ray p u 0 = p := by simp [ray]

def H₂ (f : E → G) (p u v : E) := fderiv ℝ (fderiv ℝ f) p u v
def Q₂ (f : E → G) (p u : E) := iteratedDeriv 2 (f ∘ ray p u) 0

theorem ray_two {p : E} {f : E → G} (h : ContDiffAt ℝ 2 f p) (u : E) :
    Q₂ f p u = H₂ f p u u := by
  have hs : ContDiffAt ℝ 1 (fderiv ℝ f) p := h.fderiv_right (by norm_num)
  have hd := ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ray_deriv p u 0) (ray_zero p u).symm).clm_apply (hasDerivAt_const (0:ℝ) u)
  have ev : deriv (f ∘ ray p u) =ᶠ[𝓝 0] fun t => fderiv ℝ f (ray p u t) u := by
    have hr : Tendsto (ray p u) (𝓝 0) (𝓝 p) := by
      simpa using (ray_deriv p u 0).continuousAt.tendsto
    filter_upwards [hr.eventually (h.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (ray_deriv p u t)).deriv
  unfold Q₂ H₂
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, ev.deriv.eq_of_nhds]
  simpa only [map_zero,add_zero,Function.comp_def] using hd.deriv

theorem mixed_polarization {p u v : E} {f : E → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    H₂ f p u v = (Q₂ f p (u+v) - Q₂ f p u - Q₂ f p v)/2 := by
  have sym : H₂ f p u v = H₂ f p v u :=
    hf.isSymmSndFDerivAt (by simp) u v
  rw [ray_two hf, ray_two hf, ray_two hf]
  unfold H₂ at *
  have dist (a b : E →L[ℝ] ℝ) (w : E) : (a+b) w = a w + b w := rfl
  simp only [map_add, dist, sym]
  ring

theorem mixed_limit {p u v : E} {S : ℕ → E → ℝ} {I : E → ℝ}
    (hS : ∀ᶠ n in atTop, ContDiffAt ℝ 2 (S n) p)
    (hI : ContDiffAt ℝ 2 I p)
    (h : ∀ w ∈ ({u, v, u+v} : Set E),
      Tendsto (fun n => Q₂ (S n) p w) atTop (𝓝 (Q₂ I p w))) :
    Tendsto (fun n => H₂ (S n) p u v) atTop (𝓝 (H₂ I p u v)) := by
  rw [mixed_polarization hI]
  apply ((((h (u+v) (by simp)).sub (h u (by simp))).sub (h v (by simp))).div_const 2).congr'
  filter_upwards [hS] with n hn
  exact (mixed_polarization hn).symm

#print axioms mixed_limit

/-- The genuine second derivative of an action measured through a
nonlinear source. The term linear in the action derivative survives
off shell even if a first-order source direction is invisible. -/
theorem path_chain {p : E} {f : G → ℝ} {g : E → G}
    (hf : ContDiffAt ℝ 2 f (g p)) (hg : ContDiffAt ℝ 2 g p) (u v : E) :
    H₂ (f ∘ g) p u v =
      H₂ f (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) +
        fderiv ℝ f (g p) (H₂ g p u v) := by
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ f) (g p) := hf.fderiv_right (by norm_num)
  have hg' : ContDiffAt ℝ 1 (fderiv ℝ g) p := hg.fderiv_right (by norm_num)
  have h := (((hf'.differentiableAt (by norm_num)).hasFDerivAt.comp p
    (hg.differentiableAt (by norm_num)).hasFDerivAt).clm_comp
    (hg'.differentiableAt (by norm_num)).hasFDerivAt)
  have ev : (fderiv ℝ (f ∘ g)) =ᶠ[𝓝 p]
      fun x => (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := by
    filter_upwards [hg.eventually (by simp),
      hg.continuousAt.tendsto.eventually (hf.eventually (by simp))] with x hx hy
    exact fderiv_comp x (hy.differentiableAt (by norm_num)) (hx.differentiableAt (by norm_num))
  unfold H₂
  rw [(h.congr_of_eventuallyEq ev).fderiv]
  exact add_comm _ _

/-- A bilinear contraction B of two copies of the coframe, for example
B(e,d)(X,Y) = η(e X,d Y), with the same contraction for all mesh levels. -/
def metric (B : E →L[ℝ] E →L[ℝ] G) (x : E) := B x x

theorem metric_smooth (B : E →L[ℝ] E →L[ℝ] G) : ContDiff ℝ 2 (metric B) :=
  B.contDiff.clm_apply contDiff_id

theorem metric_first (B : E →L[ℝ] E →L[ℝ] G) (x : E) :
    fderiv ℝ (metric B) x = (B + B.flip) x := by
  have h := (B.hasFDerivAt (x:=x)).clm_apply (hasFDerivAt_id (𝕜:=ℝ) x)
  exact h.fderiv

theorem metric_second (B : E →L[ℝ] E →L[ℝ] G) (p u v : E) :
    H₂ (metric B) p u v = B u v + B v u := by
  have h : fderiv ℝ (metric B) = ⇑(B+B.flip) := funext (metric_first B)
  unfold H₂
  rw [h, (B+B.flip).hasFDerivAt.fderiv]
  rfl

theorem coframe_chain (B : E →L[ℝ] E →L[ℝ] G) {p : E} {f : G → ℝ}
    (hf : ContDiffAt ℝ 2 f (metric B p)) (u v : E) :
    H₂ (f ∘ metric B) p u v =
      H₂ f (metric B p) (B p u + B u p) (B p v + B v p) +
        fderiv ℝ f (metric B p) (B u v + B v u) := by
  rw [path_chain hf (metric_smooth B).contDiffAt, metric_second, metric_first]
  rfl

#print axioms coframe_chain

end SAQG.Sections.Gravity.ReggeInterpolation.Mixed8
