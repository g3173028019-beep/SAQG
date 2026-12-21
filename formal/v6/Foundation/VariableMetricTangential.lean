import Foundation.VariableMetricFunctional

/-! Tangential flow of the same canonical data varies the true
target metric through its position argument. The mixed normal–
tangential test is exactly a boundary flux, not assumed zero.
The C–C bracket itself is the metric-independent theorem already
proved for these same canonical variables. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (D : SmoothCanonicalCut E X) (G : SmoothTargetMetric E)

theorem metricJetVariation_combo (T : ℝ) (B : LocalTwoForm E) (base : E →L[ℝ] X)
    (N : X → ℝ) (z q pc u u' v : E) (α β : ℝ) :
    metricJetVariation G T B base N z q pc (α • u) (α • u'+β • q) (α • v+β • pc) =
      α * metricJetVariation G T B base N z q pc u u' v +
      β * metricJetVariation G T B base N z q pc 0 q pc := by
  unfold metricJetVariation metricJetR
  have hsmul (r : ℝ) (L : E →L[ℝ] E) (x : E) : (r • L) x = r • L x := rfl
  have hzero (x : E) : (0 : E →L[ℝ] E) x = 0 := rfl
  simp only [metricDirectional_smul,metricDirectional,map_smul,map_zero,hsmul,hzero,
    inner_zero_right,inner_add_right,real_inner_smul_right,mul_zero,sub_zero,smul_eq_mul,add_zero]
  ring

theorem metricJetVariation_homogeneous (T : ℝ) (B : LocalTwoForm E)
    (hB : IsSkewPotential B) (base : E →L[ℝ] X) (N : X → ℝ) (z q pc : E)
    (h : 0 < metricRad G T z (mechanicalMomentum B z q pc) q) :
    metricJetVariation G T B base N z q pc 0 q pc = metricJetDensity G T B base N z q pc := by
  let p := mechanicalMomentum B z q pc
  let e := metricEnergy G T z p q
  let f := metricJetF G T B base N z q pc
  have he : e^2 = metricRad G T z p q := Real.sq_sqrt h.le
  have hem : e ≠ 0 := (metricEnergy_positive G T z p q h).ne'
  have hBf : ⟪f,pc⟫+⟪B z f,q⟫ = ⟪f,p⟫ := by
    rw [hB z f q]
    unfold p mechanicalMomentum
    rw [inner_sub_right]
    ring
  unfold metricJetVariation metricJetR
  have hzero (x : E) : (0 : E →L[ℝ] E) x = 0 := rfl
  simp only [metricDirectional,map_zero,hzero,inner_zero_right,mul_zero,sub_zero,zero_add,add_zero]
  unfold metricJetK
  rw [inner_add_left,show ∀ x y z : ℝ, x+(y+z) = (x+z)+y by intros; ring]
  change (⟪f,pc⟫+⟪B z f,q⟫)+⟪(N (base z)*T^2/e) • G.lower z q,q⟫ = N (base z)*e
  rw [hBf,real_inner_smul_left]
  change ⟪(N (base z)/e) • G.raise z p,p⟫ + (N (base z)*T^2/e)*⟪G.lower z q,q⟫ = N (base z)*e
  rw [real_inner_smul_left,real_inner_comm p (G.raise z p),real_inner_comm q (G.lower z q)]
  have hR : ⟪p,G.raise z p⟫ + T^2*⟪q,G.lower z q⟫ = e^2 := he.symm
  calc
    _ = (N (base z)/e) * (⟪p,G.raise z p⟫ + T^2*⟪q,G.lower z q⟫) := by ring
    _ = _ := by rw [hR]; field_simp

noncomputable def variableCutDensity (N : SmoothLapse X) (s : ℝ) : ℝ :=
  metricJetDensity G D.tension D.potential D.base N.field (D.z s) (actualTangent D s) (D.pCan s)

theorem variableCutDensity_derivative (N : SmoothLapse X) (s : ℝ) :
    deriv (variableCutDensity D G N) s =
      metricJetVariation G D.tension D.potential D.base N.field (D.z s)
        (actualTangent D s) (D.pCan s) (actualTangent D s)
        (deriv (actualTangent D) s) (deriv D.pCan s) :=
  (metricJetDensity_hasDerivAt G D.tension D.potential D.base N.field D.B_skew
    (D.B_smooth.differentiable (by decide) _) (N.smooth.differentiable (by decide) _)
    (D.z_smooth.differentiable (by decide) s).hasDerivAt
    ((tangent_contDiff_one D).differentiable (by decide) s).hasDerivAt
    (D.p_smooth.differentiable (by decide) s).hasDerivAt (variedMetricRad_pos D G s)).deriv

theorem variableCutDensity_contDiff_one (N : SmoothLapse X) :
    ContDiff ℝ 1 (variableCutDensity D G N) :=
  (smear_contDiff_one D N).mul (variedMetricEnergy_contDiff_one D G)

theorem mixed_variable_tangent_density (N : SmoothLapse X) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (s : ℝ) :
    metricJetVariation G D.tension D.potential D.base N.field (D.z s)
      (actualTangent D s) (D.pCan s) (tangentFlowZ D v s)
      (deriv (tangentFlowZ D v) s) (tangentFlowP D v s) =
        deriv (fun y => v y * variableCutDensity D G N y) s := by
  unfold tangentFlowZ tangentFlowP
  rw [deriv_smul_cut (hv.differentiable (by decide) s)
      ((tangent_contDiff_one D).differentiable (by decide) s),
    deriv_smul_cut (hv.differentiable (by decide) s) (D.p_smooth.differentiable (by decide) s),
    add_comm (deriv v s • actualTangent D s),add_comm (deriv v s • D.pCan s),
    metricJetVariation_combo]
  rw [metricJetVariation_homogeneous G D.tension D.potential D.B_skew D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) (variedMetricRad_pos D G s),
    ← variableCutDensity_derivative D G N s]
  have h : HasDerivAt (fun y : ℝ => v y * variableCutDensity D G N y)
      (deriv v s * variableCutDensity D G N s + v s * deriv (variableCutDensity D G N) s) s :=
    (hv.differentiable (by decide) s).hasDerivAt.mul
      ((variableCutDensity_contDiff_one D G N).differentiable (by decide) s).hasDerivAt
  rw [h.deriv]
  change v s*deriv (variableCutDensity D G N) s+deriv v s*variableCutDensity D G N s = _
  ring

theorem mixed_variable_tangent_exact_boundary (N : SmoothLapse X) (v : ℝ → ℝ)
    (hv : ContDiff ℝ 1 v) (l r : ℝ) :
    (∫ s in l..r, metricJetVariation G D.tension D.potential D.base N.field (D.z s)
      (actualTangent D s) (D.pCan s) (tangentFlowZ D v s) (deriv (tangentFlowZ D v) s)
      (tangentFlowP D v s)) = v r*variableCutDensity D G N r-v l*variableCutDensity D G N l := by
  have hc : ContDiff ℝ 1 (fun s => v s*variableCutDensity D G N s) :=
    hv.mul (variableCutDensity_contDiff_one D G N)
  simp_rw [mixed_variable_tangent_density D G N v hv]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hc.differentiable (by decide) s).hasDerivAt)
    ((hc.continuous_deriv (by decide)).intervalIntegrable l r)

end SAQG.Foundation.NormalCut
