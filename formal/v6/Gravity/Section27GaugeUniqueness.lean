import Gravity.Section27ClosedPulse

/-! The uniqueness part of the closed-screen shift statement from the
actual weak Green identity and actual chain-rule paths. A positive
support area, positive screen metric and connected traversable atlas
are geometric inputs; elliptic existence/smoothness is not inferred. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
namespace SAQG.Full.Gravity.ProductScreen

def dirichletQuad (a b c x y : ℝ) : ℝ := a*x^2+2*b*x*y+c*y^2

theorem exact_dirichlet_cofactor (a b c x y : ℝ) (ha : a≠0) :
    dirichletQuad a b c x y=a*(x+(b/a)*y)^2+((a*c-b^2)/a)*y^2 := by
  unfold dirichletQuad
  field_simp [ha] <;> ring

theorem exact_dirichlet_positive (a b c x y : ℝ) (ha : 0<a) (hd : 0<a*c-b^2) :
    0≤dirichletQuad a b c x y ∧ (dirichletQuad a b c x y=0 ↔ x=0 ∧ y=0) := by
  have hg : 0<(a*c-b^2)/a := div_pos hd ha
  rw [exact_dirichlet_cofactor a b c x y ha.ne']
  constructor
  · exact add_nonneg (mul_nonneg ha.le (sq_nonneg _)) (mul_nonneg hg.le (sq_nonneg _))
  · constructor
    · intro h
      have hy : y=0 := by
        by_contra hny
        have hp : 0<((a*c-b^2)/a)*y^2 := mul_pos hg (sq_pos_of_ne_zero hny)
        have hn : 0≤a*(x+b/a*y)^2 := mul_nonneg ha.le (sq_nonneg _)
        linarith
      subst y
      simp only [mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0)] at h
      exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left ha.ne'),rfl⟩
    · rintro ⟨rfl,rfl⟩
      simp

theorem actual_closed_harmonic_gauge_uniqueness
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    [Measure.IsOpenPosMeasure μ] (x₀ : X)
    (F : ℝ) (hF : F≠0) (U V L a b c gx gy : X→ℝ)
    (positiveMetric : ∀ x, 0<a x ∧ 0<a x*c x-(b x)^2)
    (sourceDifference : ∀ x,F*L x=0)
    (energyCont : Continuous (fun x=>dirichletQuad (a x) (b x) (c x) (gx x) (gy x)))
    (energyIntegrable : Integrable (fun x=>dirichletQuad (a x) (b x) (c x) (gx x) (gy x)) μ)
    (green : (∫ x,(U x-V x)*L x ∂μ)=
      -(∫ x,dirichletQuad (a x) (b x) (c x) (gx x) (gy x) ∂μ))
    (connectedPaths : ∀ x y, ∃ γ : ℝ→X, ∃ du dv : ℝ→ℝ,
      γ 0=x ∧ γ 1=y ∧ ContinuousOn (fun t=>U (γ t)-V (γ t)) (Icc 0 1) ∧
      ∀ t∈Ioo (0:ℝ) 1,
        HasDerivAt (fun s=>U (γ s)-V (γ s)) (gx (γ t)*du t+gy (γ t)*dv t) t) :
    ∃ shift : ℝ, ∀ x,U x=V x+shift := by
  have hl (x : X) : L x=0 := (mul_eq_zero.mp (sourceDifference x)).resolve_left hF
  have he : (∫ x,dirichletQuad (a x) (b x) (c x) (gx x) (gy x) ∂μ)=0 := by
    have h : (0:ℝ)= -(∫ x,dirichletQuad (a x) (b x) (c x) (gx x) (gy x) ∂μ) := by
      simpa only [hl,mul_zero,integral_zero] using green
    exact neg_eq_zero.mp h.symm
  have nonnegative (x : X) : 0≤dirichletQuad (a x) (b x) (c x) (gx x) (gy x) :=
    (exact_dirichlet_positive _ _ _ _ _ (positiveMetric x).1 (positiveMetric x).2).1
  have hquad (x : X) : dirichletQuad (a x) (b x) (c x) (gx x) (gy x)=0 := by
    by_contra hn
    have h := integral_pos_of_integrable_nonneg_ne_zero energyCont energyIntegrable nonnegative hn
    rw [he] at h
    exact lt_irrefl (0:ℝ) h
  have hz (x : X) : gx x=0 ∧ gy x=0 :=
    (exact_dirichlet_positive _ _ _ _ _ (positiveMetric x).1 (positiveMetric x).2).2.mp (hquad x)
  refine ⟨U x₀-V x₀,fun x=>?_⟩
  obtain ⟨γ,du,dv,h0,h1,hcont,hd⟩ := connectedPaths x₀ x
  have hd0 (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt (fun s=>U (γ s)-V (γ s)) 0 t := by
    simpa only [(hz (γ t)).1,(hz (γ t)).2,zero_mul,add_zero] using hd t ht
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0:ℝ)≤1) hcont hd0
    (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_zero,h0,h1] at heq
  linarith

#print axioms exact_dirichlet_cofactor
#print axioms exact_dirichlet_positive
#print axioms actual_closed_harmonic_gauge_uniqueness
end SAQG.Full.Gravity.ProductScreen
