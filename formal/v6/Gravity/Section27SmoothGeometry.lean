import Gravity.Section27SmoothChart
import Gravity.Section27IntrinsicCompatibility

/-! Discharging the metric-compatibility smoothness premises for
genuine C² transverse chart data and its C¹ inverse. The pulse's
actual gradient derivative follows likewise from a C² screen H. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace SAQG.Full.Gravity.ProductScreen

private theorem lift_stays_at_same_u (p : Point) (d : SIndices) (t : ℝ) :
    (shift p (liftIndex d) t).u=p.u := by
  fin_cases d <;> simp [shift,liftIndex,Fin.ext_iff]

private theorem lift_is_screen_shift (p : Point) (d : SIndices) (t : ℝ) :
    (shift p (liftIndex d) t).xy=shiftScreen p.xy d t := by
  fin_cases d <;> simp [shift,liftIndex,shiftScreen,Point.xy,Fin.ext_iff]

private theorem differentiable_transverse_line (x : ℝ×ℝ) (d : SIndices) :
    Differentiable ℝ (fun t=>shiftScreen x d t) := by
  simp_rw [shift_screen_is_affine]
  have hc : Differentiable ℝ (fun _ : ℝ=>x) := differentiable_const x
  have hd : Differentiable ℝ (fun t : ℝ=>t • screenAxis d) :=
    Differentiable.smul_const differentiable_id (screenAxis d)
  exact hc.add hd

private theorem joint_screen_gamma_differentiable (D : Fields)
    (hJoint : ∀ i j, ContDiff ℝ 2 (fun x=>D.h x i j))
    (hiJoint : ∀ i j, ContDiff ℝ 1 (fun x=>D.hi x i j)) (k i j : SIndices) :
    let gamma (x : ℝ×ℝ) := (1/2:ℝ)*s2 (fun l => D.hi x k l *
      (partialScreen (fun z=>D.h z l j) x i+partialScreen (fun z=>D.h z l i) x j-
        partialScreen (fun z=>D.h z i j) x l))
    Differentiable ℝ gamma := by
  intro gamma
  have hd (i j d : SIndices) : Differentiable ℝ (fun x=>partialScreen (fun z=>D.h z i j) x d) :=
    fun x=>actual_C2_first_partial_differentiable _ (hJoint i j) x d
  have hh (l : SIndices) : Differentiable ℝ (fun x=>D.hi x k l) :=
    (hiJoint k l).differentiable (by norm_num : (1:WithTop ℕ∞)≠0)
  have H (l : SIndices) := (hh l).mul (((hd l j i).add (hd l i j)).sub (hd i j l))
  exact (Differentiable.add (H 0) (H 1)).const_mul _

theorem actual_screen_einstein_from_genuine_smooth_chart (D : Fields) (p : Point)
    (hdet : 0<detScreen D p)
    (hJoint : ∀ i j, ContDiff ℝ 2 (fun x=>D.h x i j))
    (hiJoint : ∀ i j, ContDiff ℝ 1 (fun x=>D.hi x i j))
    (i j : SIndices) :
    einstein D p (liftIndex i) (liftIndex j)=0 := by
  apply actual_quiet_intrinsic_screen_einstein D p hdet _ _ i j
  · intro d k i j
    have h := (joint_screen_gamma_differentiable D hJoint hiJoint k i j).comp
      (differentiable_transverse_line p.xy d)
    simp only [gammaBar,dh,lift_is_screen_shift]
    exact h.differentiableAt
  · intro c d a b
    simpa only [coordDeriv,dh,lift_is_screen_shift,partialScreen] using
      actual_C2_screen_mixed_commute (fun x=>D.h x a b) (hJoint a b) p.xy c d

theorem actual_height_partial_along_screen (D : Fields) (p : Point) (i : SIndices) :
    dH D p (liftIndex i)=partialScreen (D.H p.u) p.xy i := by
  simp only [dH,coordDeriv,height,partialScreen,lift_stays_at_same_u,lift_is_screen_shift]

theorem actual_weighted_pulse_flux_from_genuine_smooth_chart (D : Fields) (p : Point)
    (hdet : 0<detScreen D p)
    (HSmooth : ContDiff ℝ 2 (D.H p.u))
    (hiJoint : ∀ i j, ContDiff ℝ 1 (fun x=>D.hi x i j)) :
    areaDensity D p*screenLaplacian D p=
      s2 (fun i=>coordDeriv (fun q=>areaGradFlux D q i) p (liftIndex i)) := by
  apply actual_weighted_laplacian_is_flux_divergence D p hdet
  intro i
  have hd (j : SIndices) : Differentiable ℝ (fun x=>partialScreen (D.H p.u) x j) :=
    fun x=>actual_C2_first_partial_differentiable _ HSmooth x j
  have hhi (j : SIndices) := (hiJoint i j).differentiable (by norm_num : (1:WithTop ℕ∞)≠0)
  have h := (((hhi 0).mul (hd 0)).add ((hhi 1).mul (hd 1))).comp
    (differentiable_transverse_line p.xy i)
  simp only [gradH,s2,actual_height_partial_along_screen,lift_stays_at_same_u,lift_is_screen_shift]
  exact h.differentiableAt

#print axioms actual_screen_einstein_from_genuine_smooth_chart
#print axioms actual_height_partial_along_screen
#print axioms actual_weighted_pulse_flux_from_genuine_smooth_chart
end SAQG.Full.Gravity.ProductScreen
