import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
/-! Pinned §12, wedge:tilted to wedge:obstruction (TeX 3815–3909).
The mathematical input is the printed off-axis length ratio, not the equality of
that ratio with the independently varied six-cell gravitational action.
No equal-Gram approximation is used for its finite sign or curvature. -/
namespace SAQG.Causal.Section12
open Filter Set
open scoped Topology
noncomputable section
/-- Geometry-only factor in r/C after multiplying by p²; U,V are
the two measured polar squared lengths, E is the equatorial mean. -/
def wedgeRate (E U V h : ℝ) : ℝ :=
  (2*E+((1+h)^2*U/(1-h)+(1-h)^2*V/(1+h))/2) /
    ((E+h*U/(1-h))*(E-h*V/(1+h)))

private def compactRate (E U V h : ℝ) : ℝ :=
  (4*E*(1-h^2)+(1+h)^3*U+(1-h)^3*V) /
    (2*(E+h*(U-E))*(E-h*(V-E)))

private theorem compact_eq (E U V h : ℝ) (a : 1-h≠0) (b : 1+h≠0)
    (c : E+h*(U-E)≠0) (d : E-h*(V-E)≠0) :
    wedgeRate E U V h = compactRate E U V h := by
  have C : E+h*U/(1-h) = (E+h*(U-E))/(1-h) := by field_simp; ring
  have D : E-h*V/(1+h) = (E-h*(V-E))/(1+h) := by field_simp; ring
  unfold wedgeRate compactRate
  rw [C,D]
  field_simp
  <;> ring

/-- The central difference divided by h² admits this positive expression,
which remains regular at h=0 and at E=U and E=V. -/
def curvatureQuotient (E U V h : ℝ) : ℝ :=
  (U^3/((E+h*(U-E))*(E-h*(U-E)))+
   V^3/((E+h*(V-E))*(E-h*(V-E))))/E^2

theorem wedge_rate_exact_symmetric (E U V h : ℝ) (he : E≠0)
    (a : 1-h≠0) (b : 1+h≠0)
    (u₁ : E+h*(U-E)≠0) (u₂ : E-h*(U-E)≠0)
    (v₁ : E+h*(V-E)≠0) (v₂ : E-h*(V-E)≠0) :
    wedgeRate E U V h+wedgeRate E U V (-h)-2*wedgeRate E U V 0 =
        h^2*curvatureQuotient E U V h := by
  rw [compact_eq _ _ _ h a b u₁ v₂,
      compact_eq _ _ _ (-h) (by simpa using b) (by simpa [sub_eq_add_neg] using a)
        (by simpa [sub_eq_add_neg] using u₂) (by simpa [sub_eq_add_neg] using v₁)]
  simp only [wedgeRate,compactRate,curvatureQuotient,add_zero,sub_zero,one_pow,div_one,
    zero_mul,zero_div,one_mul,neg_mul,sub_neg_eq_add]
  field_simp [he,u₁,u₂,v₁,v₂,show E + -(h*(U-E)) ≠0 from u₂]
  <;> ring

theorem wedge_rate_strict (E U V h : ℝ) (he : 0<E) (hu : 0<U) (hv : 0<V)
    (hz : h≠0) (ha : |h|<1) (au : |h*(U-E)|<E) (av : |h*(V-E)|<E) :
    0 < wedgeRate E U V h+wedgeRate E U V (-h)-2*wedgeRate E U V 0 := by
  obtain ⟨H,J⟩ := abs_lt.mp ha
  obtain ⟨A,B⟩ := abs_lt.mp au
  obtain ⟨C,D⟩ := abs_lt.mp av
  have u₁ : 0<E+h*(U-E) := by linarith
  have u₂ : 0<E-h*(U-E) := by linarith
  have v₁ : 0<E+h*(V-E) := by linarith
  have v₂ : 0<E-h*(V-E) := by linarith
  rw [wedge_rate_exact_symmetric _ _ _ _ he.ne' (by linarith) (by linarith)
        u₁.ne' u₂.ne' v₁.ne' v₂.ne']
  unfold curvatureQuotient
  positivity

theorem wedge_rate_slope_curvature {E U V p R : ℝ} (he : 0<E) (hp : 0<p) (hr : 0<R) :
    Tendsto (fun b : ℝ =>
      ((wedgeRate E U V (-(p*b/R))+wedgeRate E U V (p*b/R)-2*wedgeRate E U V 0)/p^2)/b^2)
      (𝓝[≠] 0) (𝓝 ((U^3+V^3)/(R^2*E^4))) := by
  let h : ℝ→ℝ := fun b => -(p*b/R)
  have hC : Continuous h := by unfold h;fun_prop
  have hZ : h 0 = 0 := by simp [h]
  have tests (g : ℝ→ℝ) (cg : Continuous g) (ng : g 0≠0) :
      ∀ᶠ b in 𝓝 (0:ℝ), g (h b)≠0 := (cg.comp hC).continuousAt.eventually_ne (by simpa [hZ] using ng)
  have good := (tests (fun z => 1-z) (by fun_prop) (by norm_num)).and
    ((tests (fun z => 1+z) (by fun_prop) (by norm_num)).and
    ((tests (fun z => E+z*(U-E)) (by fun_prop) (by simpa using he.ne')).and
    ((tests (fun z => E-z*(U-E)) (by fun_prop) (by simpa using he.ne')).and
    ((tests (fun z => E+z*(V-E)) (by fun_prop) (by simpa using he.ne')).and
      (tests (fun z => E-z*(V-E)) (by fun_prop) (by simpa using he.ne'))))))
  have con : ContinuousAt (fun b : ℝ => curvatureQuotient E U V (h b)/R^2) 0 := by
    unfold curvatureQuotient
    fun_prop (disch := simp [hZ,he.ne',hr.ne'])
  have lim := con.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] 0 ≤ 𝓝 (0:ℝ))
  have val : curvatureQuotient E U V (h 0)/R^2 = (U^3+V^3)/(R^2*E^4) := by
    rw [hZ]; unfold curvatureQuotient; simp only [zero_mul,add_zero,sub_zero];field_simp <;> ring
  rw [← val]
  apply lim.congr'
  filter_upwards [good.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b H nb
  rcases H with ⟨a,c,d,e,f,g⟩
  have nb' : b ≠ 0 := nb
  have eq := wedge_rate_exact_symmetric E U V (h b) he.ne' a c d e f g
  have nH : -(h b)=p*b/R := by simp [h]
  change _ = ((wedgeRate E U V (h b)+wedgeRate E U V (p*b/R)-_)/p^2)/b^2
  rw [← nH,eq]
  change _ = (( (-(p*b/R))^2 * _ ) / p^2)/b^2
  field_simp [hp.ne',hr.ne',nb'] <;> ring

#print axioms wedge_rate_exact_symmetric
#print axioms wedge_rate_strict
#print axioms wedge_rate_slope_curvature
end
end SAQG.Causal.Section12
