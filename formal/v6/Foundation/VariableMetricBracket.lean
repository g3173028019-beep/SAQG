import Foundation.VariableMetricJet

/-! Normal bracket on an actual variable target metric chart.
The old cut supplies the same canonical variables and ambient
projection; the new inverse metric is used at every position,
not frozen in derivatives. The coordinate and compatible-
connection forms agree on the antisymmetrized bracket. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem metricRad_pos_of_shellRad_pos (G : SmoothTargetMetric E) (T : ℝ) (hT : 0 < T)
    (z p q : E) (h : 0 < shellRad T p q) : 0 < metricRad G T z p q := by
  have hq : 0 ≤ ⟪q,G.lower z q⟫ := by
    by_cases hq : q = 0
    · simp [hq]
    · rw [real_inner_comm (G.lower z q) q]
      exact (G.lower_positive z q hq).le
  by_cases hp : p = 0
  · have hq0 : q ≠ 0 := by
      intro eq
      simp [hp,eq,shellRad] at h
    have hq1 : 0 < ⟪q,G.lower z q⟫ := by
      rw [real_inner_comm (G.lower z q) q]
      exact G.lower_positive z q hq0
    simp only [metricRad,hp,map_zero,inner_zero_left,zero_add]
    exact mul_pos (pow_pos hT _) hq1
  · have hi : G.raise z p ≠ 0 := by
      intro he
      apply hp
      have := G.lower_raise z p
      rw [he,map_zero] at this
      exact this.symm
    have hP : 0 < ⟪p,G.raise z p⟫ := by
      simpa only [G.lower_raise] using G.lower_positive z (G.raise z p) hi
    exact add_pos_of_pos_of_nonneg hP (mul_nonneg (sq_nonneg _) hq)

variable (D : SmoothCanonicalCut E X) (G : SmoothTargetMetric E)

noncomputable def variedMetricEnergy (s : ℝ) : ℝ :=
  metricEnergy G D.tension (D.z s) (actualMomentum D s) (actualTangent D s)

theorem variedMetricRad_pos (s : ℝ) :
    0 < metricRad G D.tension (D.z s) (actualMomentum D s) (actualTangent D s) :=
  metricRad_pos_of_shellRad_pos G D.tension D.tension_pos _ _ _ (D.regular s)

theorem variedMetricEnergy_pos (s : ℝ) : 0 < variedMetricEnergy D G s :=
  metricEnergy_positive G _ _ _ _ (variedMetricRad_pos D G s)

noncomputable def metricFzero (s : ℝ) : E :=
  (variedMetricEnergy D G s)⁻¹ • G.raise (D.z s) (actualMomentum D s)

noncomputable def metricKzero (s : ℝ) : E :=
  (D.tension^2/variedMetricEnergy D G s) • G.lower (D.z s) (actualTangent D s) +
    D.potential (D.z s) (metricFzero D G s)

noncomputable def metricNormalF (N : SmoothLapse X) (s : ℝ) : E := smear D N s • metricFzero D G s
noncomputable def metricNormalK (N : SmoothLapse X) (s : ℝ) : E := smear D N s • metricKzero D G s

theorem metricNormalF_is_jet (N : SmoothLapse X) (s : ℝ) :
    metricNormalF D G N s = metricJetF G D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) := by
  unfold metricNormalF metricFzero smear metricJetF variedMetricEnergy actualMomentum
  simp only [smul_smul,div_eq_mul_inv]

theorem metricNormalK_is_jet (N : SmoothLapse X) (s : ℝ) :
    metricNormalK D G N s = metricJetK G D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) := by
  unfold metricNormalK metricKzero metricJetK
  rw [smul_add,smul_smul,← map_smul (D.potential (D.z s))]
  change (smear D N s * (D.tension^2/variedMetricEnergy D G s)) •
      G.lower (D.z s) (actualTangent D s) + D.potential (D.z s) (metricNormalF D G N s) = _
  rw [metricNormalF_is_jet]
  unfold smear variedMetricEnergy actualMomentum
  simp only [div_eq_mul_inv,mul_assoc]

theorem variedMetricEnergy_contDiff_one : ContDiff ℝ 1 (variedMetricEnergy D G) := by
  have hp := momentum_contDiff_one D
  have hq := tangent_contDiff_one D
  have hz : ContDiff ℝ 1 D.z := D.z_smooth.of_le (by decide)
  have hP := (G.raise_smooth.comp hz).clm_apply hp
  have hQ := (G.lower_smooth.comp hz).clm_apply hq
  have hr : ContDiff ℝ 1 (fun s => metricRad G D.tension (D.z s)
      (actualMomentum D s) (actualTangent D s)) :=
    (hp.inner ℝ hP).add (contDiff_const.mul (hq.inner ℝ hQ))
  exact hr.sqrt (fun s => (variedMetricRad_pos D G s).ne')

theorem metricFzero_contDiff_one : ContDiff ℝ 1 (metricFzero D G) := by
  have hz : ContDiff ℝ 1 D.z := D.z_smooth.of_le (by decide)
  exact ((variedMetricEnergy_contDiff_one D G).inv (fun s => (variedMetricEnergy_pos D G s).ne')).smul
    ((G.raise_smooth.comp hz).clm_apply (momentum_contDiff_one D))

theorem metricKzero_contDiff_one : ContDiff ℝ 1 (metricKzero D G) := by
  have hz : ContDiff ℝ 1 D.z := D.z_smooth.of_le (by decide)
  exact ((contDiff_const.div (variedMetricEnergy_contDiff_one D G)
      (fun s => (variedMetricEnergy_pos D G s).ne')).smul
      ((G.lower_smooth.comp hz).clm_apply (tangent_contDiff_one D))).add
    ((D.B_smooth.comp hz).clm_apply (metricFzero_contDiff_one D G))

theorem metricNormalK_contDiff_one (N : SmoothLapse X) : ContDiff ℝ 1 (metricNormalK D G N) :=
  (smear_contDiff_one D N).smul (metricKzero_contDiff_one D G)

theorem metricNormalK_derivative (N : SmoothLapse X) (s : ℝ) :
    deriv (metricNormalK D G N) s =
      deriv (smear D N) s • metricKzero D G s + smear D N s • deriv (metricKzero D G) s := by
  have hn := ((smear_contDiff_one D N).differentiable (by decide) s).hasDerivAt
  have hk := ((metricKzero_contDiff_one D G).differentiable (by decide) s).hasDerivAt
  have hd : HasDerivAt (metricNormalK D G N)
      (smear D N s • deriv (metricKzero D G) s + deriv (smear D N) s • metricKzero D G s) s :=
    hn.smul hk
  exact hd.deriv.trans (add_comm _ _)

theorem metricKzero_pair_metricFzero (s : ℝ) :
    ⟪metricKzero D G s,metricFzero D G s⟫ =
      D.tension^2/(variedMetricEnergy D G s)^2 * actualConstraint D s := by
  unfold metricKzero
  rw [inner_add_left,skewPotential_diagonal D.potential D.B_skew,add_zero]
  unfold metricFzero actualConstraint
  rw [real_inner_smul_left,real_inner_smul_right,G.lower_symmetric,G.lower_raise,
    real_inner_comm (actualMomentum D s) (actualTangent D s)]
  field_simp [(variedMetricEnergy_pos D G s).ne']
  <;> ring

noncomputable def metricCanonicalNormal_q (N : SmoothLapse X) (s : ℝ) (u : E) : ℝ :=
  metricJetR G D.tension D.potential D.base N.field (D.z s) (actualTangent D s) (D.pCan s) u -
    ⟪deriv (metricNormalK D G N) s,u⟫

noncomputable def metricNormalBracketDensity (N M : SmoothLapse X) (s : ℝ) : ℝ :=
  metricCanonicalNormal_q D G N s (metricNormalF D G M s) -
    metricCanonicalNormal_q D G M s (metricNormalF D G N s)

noncomputable def metricAmbientShiftDensity (N M : SmoothLapse X) (s : ℝ) : ℝ :=
  smear D M s * fderiv ℝ N.field (D.base (D.z s)) (D.base (G.raise (D.z s) (actualMomentum D s))) -
    smear D N s * fderiv ℝ M.field (D.base (D.z s)) (D.base (G.raise (D.z s) (actualMomentum D s)))

noncomputable def metricTangentRemainder (N M : SmoothLapse X) (s : ℝ) : ℝ :=
  D.tension^2/(variedMetricEnergy D G s)^2 * actualConstraint D s *
    (smear D N s * deriv (smear D M) s - smear D M s * deriv (smear D N) s)

/-- Metric gradients in position are genuinely present, but their
coefficient is algebraic in NM, just like the potential terms.
The derivative-of-lapse contribution retains the actual inverse
ambient block and the exact along-ribbon remainder. -/
theorem metricNormalBracketDensity_exact (N M : SmoothLapse X) (s : ℝ) :
    metricNormalBracketDensity D G N M s =
      metricAmbientShiftDensity D G N M s + metricTangentRemainder D G N M s := by
  unfold metricNormalBracketDensity metricCanonicalNormal_q metricJetR
  rw [← metricNormalF_is_jet D G N,← metricNormalF_is_jet D G M,
    metricNormalK_derivative,metricNormalK_derivative]
  let z := D.z s
  let p := actualMomentum D s
  let q := actualTangent D s
  let e := variedMetricEnergy D G s
  let f := metricFzero D G s
  let k := metricKzero D G s
  let n := smear D N s
  let m := smear D M s
  change (e*fderiv ℝ N.field (D.base z) (D.base (m • f))+
      n/(2*e)*metricDirectional G D.tension z p q (m • f) -
      ⟪n • f,(fderiv ℝ D.potential z (m • f)) q⟫ -
      ⟪deriv (smear D N) s • k + n • deriv (metricKzero D G) s,m • f⟫) -
    (e*fderiv ℝ M.field (D.base z) (D.base (n • f))+
      m/(2*e)*metricDirectional G D.tension z p q (n • f) -
      ⟪m • f,(fderiv ℝ D.potential z (n • f)) q⟫ -
      ⟪deriv (smear D M) s • k + m • deriv (metricKzero D G) s,n • f⟫) = _
  have hsmul (r : ℝ) (L : E →L[ℝ] E) (x : E) : (r • L) x = r • L x := rfl
  simp only [map_smul,hsmul,metricDirectional_smul,inner_add_left,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
  have hk : ⟪k,f⟫ = D.tension^2/e^2 * actualConstraint D s := metricKzero_pair_metricFzero D G s
  rw [hk]
  have hM (L : SmoothLapse X) :
      fderiv ℝ L.field (D.base z) (D.base f) =
        e⁻¹ * fderiv ℝ L.field (D.base z) (D.base (G.raise z p)) := by
    change fderiv ℝ L.field (D.base z) (D.base (e⁻¹ • G.raise z p)) = _
    rw [map_smul,map_smul]
    rfl
  have ha (L : SmoothLapse X) (r : ℝ) :
      e * (r * fderiv ℝ L.field (D.base z) (D.base f)) =
        r * fderiv ℝ L.field (D.base z) (D.base (G.raise z p)) := by
    rw [hM L]
    have he : e ≠ 0 := (variedMetricEnergy_pos D G s).ne'
    field_simp
  rw [ha N,ha M]
  change _ = m*fderiv ℝ N.field (D.base z) (D.base (G.raise z p)) -
    n*fderiv ℝ M.field (D.base z) (D.base (G.raise z p)) +
      (D.tension^2/e^2*actualConstraint D s)*(n*deriv (smear D M) s-m*deriv (smear D N) s)
  ring

noncomputable def metricNormalBracket (N M : SmoothLapse X) (l r : ℝ) : ℝ :=
  ∫ s in l..r, metricNormalBracketDensity D G N M s

theorem metricNormalBracket_weak_on_constraint (N M : SmoothLapse X) (l r : ℝ)
    (h : ∀ s ∈ uIcc l r, actualConstraint D s = 0) :
    metricNormalBracket D G N M l r = ∫ s in l..r, metricAmbientShiftDensity D G N M s := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [metricNormalBracketDensity_exact,metricTangentRemainder,h s hs]
  ring

/-- Pairing the covariant derivative of a covector K with u:
partial_σ<K,u> with u fixed, minus <K,Γ_{Z'}u>. -/
noncomputable def variableMetricCovectorDerivativePair (C : CompatibleTargetConnection G)
    (N : SmoothLapse X) (s : ℝ) (u : E) : ℝ :=
  ⟪deriv (metricNormalK D G N) s,u⟫ -
    ⟪metricNormalK D G N s,C.gamma (D.z s) (actualTangent D s) u⟫

noncomputable def metricConnectionR (C : CompatibleTargetConnection G) (N : SmoothLapse X)
    (s : ℝ) (u : E) : ℝ :=
  let z := D.z s
  let p := actualMomentum D s
  let q := actualTangent D s
  let e := variedMetricEnergy D G s
  e * fderiv ℝ N.field (D.base z) (D.base u) +
    smear D N s/(2*e) *
      (-2*⟪p,C.gamma z u (G.raise z p)⟫ + 2*D.tension^2*⟪G.lower z q,C.gamma z u q⟫) -
    ⟪metricNormalF D G N s,(fderiv ℝ D.potential z u) q⟫

theorem metricConnectionR_eq (C : CompatibleTargetConnection G) (N : SmoothLapse X)
    (s : ℝ) (u : E) :
    metricConnectionR D G C N s u = metricJetR G D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) u := by
  unfold metricConnectionR metricJetR
  dsimp only
  rw [← metricDirectional_connection G C D.tension (D.z s) (actualMomentum D s) (actualTangent D s) u,
    metricNormalF_is_jet]
  rfl

/-- In the compatible-connection form, both true position
connection terms and the connection correction to the derivative of
the covector K have been included. The latter is again algebraic in
NM and cancels, without discarding any actual boundary pairing. -/
theorem metricBracket_compatible_connection (C : CompatibleTargetConnection G)
    (N M : SmoothLapse X) (s : ℝ) :
    (metricConnectionR D G C N s (metricNormalF D G M s) -
      variableMetricCovectorDerivativePair D G C N s (metricNormalF D G M s)) -
    (metricConnectionR D G C M s (metricNormalF D G N s) -
      variableMetricCovectorDerivativePair D G C M s (metricNormalF D G N s)) =
      metricAmbientShiftDensity D G N M s + metricTangentRemainder D G N M s := by
  rw [← metricNormalBracketDensity_exact D G N M]
  simp only [metricConnectionR_eq,variableMetricCovectorDerivativePair,metricNormalBracketDensity,
    metricCanonicalNormal_q]
  have h (n m : SmoothLapse X) :
      ⟪metricNormalK D G n s, C.gamma (D.z s) (actualTangent D s) (metricNormalF D G m s)⟫ =
        smear D n s * smear D m s *
          ⟪metricKzero D G s,C.gamma (D.z s) (actualTangent D s) (metricFzero D G s)⟫ := by
    simp only [metricNormalK,metricNormalF,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  rw [h N M,h M N]
  ring

end SAQG.Foundation.NormalCut
