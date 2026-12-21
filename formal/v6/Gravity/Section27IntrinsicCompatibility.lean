import Gravity.Section27Intrinsic

/-! Actual Levi–Civita metric compatibility in the quiet screen.
Differentiating it in the two chart directions and comparing mixed
partials derives the lowered curvature’s first-pair skew, rather than
assuming an intrinsic Einstein tensor or a contracted component.
The regularity arguments are classical chart differentiability of the
actual connection, and equality of actual metric mixed derivatives. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace SAQG.Full.Gravity.ProductScreen

def lowerGamma (D : Fields) (p : Point) (a b c : SIndices) : ℝ :=
  s2 (fun k=>D.h p.xy a k*gammaBar D p k b c)

theorem lower_gamma_actual_formula (D : Fields) (p : Point) (a b c : SIndices) :
    lowerGamma D p a b c=(dh D p b a c+dh D p c a b-dh D p a b c)/2 := by
  let term (k : SIndices) := (dh D p b k c+dh D p c k b-dh D p k b c)/2
  have h0 := D.inv_right p.xy a 0
  have h1 := D.inv_right p.xy a 1
  simp only [Fin.sum_univ_two] at h0 h1
  change _ = term a
  calc
    lowerGamma D p a b c =
        term 0*(if a=0 then 1 else 0)+term 1*(if a=1 then 1 else 0) := by
      simp only [lowerGamma,gammaBar,s2,term]
      linear_combination
        ((dh D p b 0 c+dh D p c 0 b-dh D p 0 b c)/2)*h0+
        ((dh D p b 1 c+dh D p c 1 b-dh D p 1 b c)/2)*h1
    _ = term a := by
      have hc : ∀ k : SIndices, k=0 ∨ k=1 := by decide
      rcases hc a with rfl | rfl <;> norm_num [Fin.ext_iff]

theorem actual_screen_metric_compatibility (D : Fields) (p : Point) (a b c : SIndices) :
    dh D p c a b =
      s2 (fun k=> D.h p.xy a k*gammaBar D p k c b)+
      s2 (fun k=> D.h p.xy b k*gammaBar D p k c a) := by
  change _ = lowerGamma D p a c b + lowerGamma D p b c a
  rw [lower_gamma_actual_formula,lower_gamma_actual_formula,
      screen_syms_in_derivative D p c b a,screen_syms_in_derivative D p b c a,
      screen_syms_in_derivative D p a c b]
  ring

theorem actual_screen_metric_line_derivative (D : Fields) (p : Point) (d a b : SIndices) :
    HasDerivAt (fun t=>D.h (shift p (liftIndex d) t).xy a b) (dh D p d a b) 0 := by
  have h := (D.h_smooth p.xy d a b).differentiable
      (by norm_num : (2:WithTop ℕ∞)≠0) 0
  have hh : ∀ t, (shift p (liftIndex d) t).xy=shiftScreen p.xy d t := by
    intro t
    fin_cases d <;> simp [shift,liftIndex,shiftScreen,Point.xy,Fin.ext_iff]
  simp_rw [hh]
  exact h.hasDerivAt

def gammaD (D : Fields) (p : Point) (d k c b : SIndices) : ℝ :=
  coordDeriv (fun q=>gammaBar D q k c b) p (liftIndex d)

theorem actual_diff_metric_compatibility (D : Fields) (p : Point) (a b c d : SIndices)
    (smoothConn : ∀ k i j : SIndices,
      DifferentiableAt ℝ (fun t => gammaBar D (shift p (liftIndex d) t) k i j) 0) :
    coordDeriv (fun q=>dh D q c a b) p (liftIndex d)=
      s2 (fun k=>dh D p d a k*gammaBar D p k c b+D.h p.xy a k*gammaD D p d k c b) +
      s2 (fun k=>dh D p d b k*gammaBar D p k c a+D.h p.xy b k*gammaD D p d k c a) := by
  have hγ (k i j : SIndices) : HasDerivAt
      (fun t=>gammaBar D (shift p (liftIndex d) t) k i j) (gammaD D p d k i j) 0 :=
    (smoothConn k i j).hasDerivAt
  have h₁ := HasDerivAt.fun_mul (actual_screen_metric_line_derivative D p d a 0) (hγ 0 c b)
  have h₂ := HasDerivAt.fun_mul (actual_screen_metric_line_derivative D p d a 1) (hγ 1 c b)
  have h₃ := HasDerivAt.fun_mul (actual_screen_metric_line_derivative D p d b 0) (hγ 0 c a)
  have h₄ := HasDerivAt.fun_mul (actual_screen_metric_line_derivative D p d b 1) (hγ 1 c a)
  have h := HasDerivAt.fun_add (HasDerivAt.fun_add h₁ h₂) (HasDerivAt.fun_add h₃ h₄)
  have he : (fun q : Point => dh D q c a b) =
      (fun q=>s2 (fun k=>D.h q.xy a k*gammaBar D q k c b)+
        s2 (fun k=>D.h q.xy b k*gammaBar D q k c a)) :=
    funext fun q=>actual_screen_metric_compatibility D q a b c
  rw [he]
  simp only [coordDeriv,s2]
  simpa only [s2,shift_zero] using h.deriv

theorem actual_intrinsic_curvature_first_skew (D : Fields) (p : Point)
    (smoothConn : ∀ d k i j : SIndices,
      DifferentiableAt ℝ (fun t=>gammaBar D (shift p (liftIndex d) t) k i j) 0)
    (mixedH : ∀ c d a b : SIndices,
      coordDeriv (fun q=>dh D q d a b) p (liftIndex c)=
       coordDeriv (fun q=>dh D q c a b) p (liftIndex d))
    (a b c d : SIndices) :
    intrinsicLowerR D p a b c d= -intrinsicLowerR D p b a c d := by
  have hL := actual_diff_metric_compatibility D p a b d c (smoothConn c)
  have hR := actual_diff_metric_compatibility D p a b c d (smoothConn d)
  have h := hL.symm.trans ((mixedH c d a b).trans hR)
  simp only [actual_screen_metric_compatibility,s2] at h
  change s2 (fun k=>D.h p.xy a k*
     (gammaD D p c k d b-gammaD D p d k c b+
      s2 (fun m=>gammaBar D p k c m*gammaBar D p m d b-
        gammaBar D p k d m*gammaBar D p m c b))) =
    -s2 (fun k=>D.h p.xy b k*
     (gammaD D p c k d a-gammaD D p d k c a+
      s2 (fun m=>gammaBar D p k c m*gammaBar D p m d a-
        gammaBar D p k d m*gammaBar D p m c a)))
  simp only [s2,D.h_sym p.xy 1 0] at h ⊢
  linear_combination h

theorem actual_quiet_intrinsic_screen_einstein (D : Fields) (p : Point)
    (hdet : 0<detScreen D p)
    (smoothConn : ∀ d k i j : SIndices,
      DifferentiableAt ℝ (fun t=>gammaBar D (shift p (liftIndex d) t) k i j) 0)
    (mixedH : ∀ c d a b : SIndices,
      coordDeriv (fun q=>dh D q d a b) p (liftIndex c)=
       coordDeriv (fun q=>dh D q c a b) p (liftIndex d))
    (i j : SIndices) :
    einstein D p (liftIndex i) (liftIndex j)=0 :=
  actual_einstein_screen D p i j
    (actual_two_dimensional_intrinsic_einstein D p hdet.ne'
      (actual_intrinsic_curvature_first_skew D p smoothConn mixedH) i j)

#print axioms lower_gamma_actual_formula
#print axioms actual_screen_metric_compatibility
#print axioms actual_diff_metric_compatibility
#print axioms actual_intrinsic_curvature_first_skew
#print axioms actual_quiet_intrinsic_screen_einstein
end SAQG.Full.Gravity.ProductScreen
