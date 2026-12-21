import Foundation.NormalEnergyJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Pointwise cancellation in the actual weak canonical normal
bracket, with lapse argument restricted to the ambient projection.
The canonical derivatives are the differentiated jet from
NormalEnergyJet, with the gradient term integrated by parts in a
separate theorem. B is the supplied skew local WZ two-form. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure SmoothCanonicalCut (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  z : ℝ → E
  pCan : ℝ → E
  base : E →L[ℝ] X
  potential : LocalTwoForm E
  tension : ℝ
  tension_pos : 0 < tension
  z_smooth : ContDiff ℝ 2 z
  p_smooth : ContDiff ℝ 1 pCan
  B_smooth : ContDiff ℝ 1 potential
  B_skew : IsSkewPotential potential
  regular : ∀ s, 0 < shellRad tension (mechanicalMomentum potential (z s) (deriv z s) (pCan s)) (deriv z s)

structure SmoothLapse (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  field : X → ℝ
  smooth : ContDiff ℝ 1 field

variable (D : SmoothCanonicalCut E X)

noncomputable def actualTangent (s : ℝ) : E := deriv D.z s
noncomputable def actualMomentum (s : ℝ) : E :=
  mechanicalMomentum D.potential (D.z s) (actualTangent D s) (D.pCan s)
noncomputable def actualEnergy (s : ℝ) : ℝ := shellEnergy D.tension (actualMomentum D s) (actualTangent D s)
noncomputable def actualConstraint (s : ℝ) : ℝ := ⟪actualMomentum D s,actualTangent D s⟫

theorem actualEnergy_strict (s : ℝ) : 0 < actualEnergy D s := shellEnergy_pos _ _ _ (D.regular s)

theorem actualConstraint_canonical (s : ℝ) :
    actualConstraint D s = ⟪D.pCan s,actualTangent D s⟫ := by
  unfold actualConstraint actualMomentum mechanicalMomentum
  rw [inner_sub_left,skewPotential_diagonal D.potential D.B_skew,sub_zero]

noncomputable def smear (N : SmoothLapse X) (s : ℝ) : ℝ := N.field (D.base (D.z s))
noncomputable def normalFzero (s : ℝ) : E := (actualEnergy D s)⁻¹ • actualMomentum D s
noncomputable def normalKzero (s : ℝ) : E :=
  (D.tension^2/actualEnergy D s) • actualTangent D s + D.potential (D.z s) (normalFzero D s)

noncomputable def normalF (N : SmoothLapse X) (s : ℝ) : E := smear D N s • normalFzero D s
noncomputable def normalK (N : SmoothLapse X) (s : ℝ) : E := smear D N s • normalKzero D s

theorem normalF_is_jet (N : SmoothLapse X) (s : ℝ) :
    normalF D N s = lapseMomentumGradient D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) := by
  unfold normalF normalFzero smear lapseMomentumGradient actualEnergy actualMomentum
  simp only [smul_smul,div_eq_mul_inv]

theorem normalK_is_jet (N : SmoothLapse X) (s : ℝ) :
    normalK D N s = lapseCanonicalJetGradient D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) := by
  unfold normalK normalKzero lapseCanonicalJetGradient
  rw [smul_add,smul_smul,← map_smul]
  change _ • _ + D.potential (D.z s) (normalF D N s) = _
  rw [normalF_is_jet]
  unfold smear actualEnergy actualMomentum
  simp only [div_eq_mul_inv,mul_assoc]

theorem tangent_contDiff_one : ContDiff ℝ 1 (actualTangent D) := D.z_smooth.deriv'

theorem momentum_contDiff_one : ContDiff ℝ 1 (actualMomentum D) := by
  have hz : ContDiff ℝ 1 D.z := D.z_smooth.of_le (by decide)
  unfold actualMomentum mechanicalMomentum
  exact D.p_smooth.sub ((D.B_smooth.comp hz).clm_apply (tangent_contDiff_one D))

theorem energy_contDiff_one : ContDiff ℝ 1 (actualEnergy D) := by
  have hp := momentum_contDiff_one D
  have hq := tangent_contDiff_one D
  have hrad : ContDiff ℝ 1 (fun s => shellRad D.tension (actualMomentum D s) (actualTangent D s)) :=
    (hp.inner ℝ hp).add (contDiff_const.mul (hq.inner ℝ hq))
  exact hrad.sqrt (fun s => (D.regular s).ne')

theorem smear_contDiff_one (N : SmoothLapse X) : ContDiff ℝ 1 (smear D N) :=
  N.smooth.comp (D.base.contDiff.comp (D.z_smooth.of_le (by decide)))

theorem normalFzero_contDiff_one : ContDiff ℝ 1 (normalFzero D) :=
  ((energy_contDiff_one D).inv (fun s => (actualEnergy_strict D s).ne')).smul (momentum_contDiff_one D)

theorem normalKzero_contDiff_one : ContDiff ℝ 1 (normalKzero D) := by
  have he := energy_contDiff_one D
  have hz : ContDiff ℝ 1 D.z := D.z_smooth.of_le (by decide)
  exact ((contDiff_const.div he (fun s => (actualEnergy_strict D s).ne')).smul (tangent_contDiff_one D)).add
    ((D.B_smooth.comp hz).clm_apply (normalFzero_contDiff_one D))

theorem normalK_contDiff_one (N : SmoothLapse X) : ContDiff ℝ 1 (normalK D N) :=
  (smear_contDiff_one D N).smul (normalKzero_contDiff_one D)

theorem normalK_derivative (N : SmoothLapse X) (s : ℝ) :
    deriv (normalK D N) s =
      deriv (smear D N) s • normalKzero D s + smear D N s • deriv (normalKzero D) s := by
  have hn := ((smear_contDiff_one D N).differentiable (by decide) s).hasDerivAt
  have hk := ((normalKzero_contDiff_one D).differentiable (by decide) s).hasDerivAt
  have hd : HasDerivAt (normalK D N)
      (smear D N s • deriv (normalKzero D) s + deriv (smear D N) s • normalKzero D s) s :=
    hn.smul hk
  exact hd.deriv.trans (add_comm _ _)

theorem normalKzero_pair_normalFzero (s : ℝ) :
    ⟪normalKzero D s,normalFzero D s⟫ =
      D.tension^2/(actualEnergy D s)^2 * actualConstraint D s := by
  unfold normalKzero
  rw [inner_add_left,skewPotential_diagonal D.potential D.B_skew,add_zero]
  unfold normalFzero actualConstraint
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (actualMomentum D s) (actualTangent D s)]
  field_simp [(actualEnergy_strict D s).ne']
  <;> ring

noncomputable def canonicalNormal_q (N : SmoothLapse X) (s : ℝ) (u : E) : ℝ :=
  lapsePositionGradient D.tension D.potential D.base N.field (D.z s) (actualTangent D s) (D.pCan s) u -
    ⟪deriv (normalK D N) s,u⟫

noncomputable def canonicalNormalBracketDensity (N M : SmoothLapse X) (s : ℝ) : ℝ :=
  canonicalNormal_q D N s (normalF D M s) - canonicalNormal_q D M s (normalF D N s)

noncomputable def ambientShiftNormalDensity (N M : SmoothLapse X) (s : ℝ) : ℝ :=
  smear D M s * fderiv ℝ N.field (D.base (D.z s)) (D.base (actualMomentum D s)) -
    smear D N s * fderiv ℝ M.field (D.base (D.z s)) (D.base (actualMomentum D s))

noncomputable def weightedTangentRemainder (N M : SmoothLapse X) (s : ℝ) : ℝ :=
  D.tension^2/(actualEnergy D s)^2 * actualConstraint D s *
    (smear D N s * deriv (smear D M) s - smear D M s * deriv (smear D N) s)

/-- Exact bracket density with the source's extrinsic lapse argument
and the along-ribbon remainder. Terms linear in the actual WZ
potential cancel by skewness and antisymmetrization; this does not
remove the corner term of an arbitrary allowed boundary variation. -/
theorem normalBracketDensity_exact (N M : SmoothLapse X) (s : ℝ) :
    canonicalNormalBracketDensity D N M s =
      ambientShiftNormalDensity D N M s + weightedTangentRemainder D N M s := by
  unfold canonicalNormalBracketDensity canonicalNormal_q lapsePositionGradient
  rw [← normalF_is_jet D N,← normalF_is_jet D M,normalK_derivative,normalK_derivative]
  change (actualEnergy D s * fderiv ℝ N.field (D.base (D.z s)) (D.base (normalF D M s)) -
      ⟪normalF D N s,(fderiv ℝ D.potential (D.z s) (normalF D M s)) (actualTangent D s)⟫ -
      ⟪deriv (smear D N) s • normalKzero D s + smear D N s • deriv (normalKzero D) s,
        normalF D M s⟫) -
    (actualEnergy D s * fderiv ℝ M.field (D.base (D.z s)) (D.base (normalF D N s)) -
      ⟪normalF D M s,(fderiv ℝ D.potential (D.z s) (normalF D N s)) (actualTangent D s)⟫ -
      ⟪deriv (smear D M) s • normalKzero D s + smear D M s • deriv (normalKzero D) s,
        normalF D N s⟫) = _
  unfold ambientShiftNormalDensity weightedTangentRemainder normalF
  have hsmul (r : ℝ) (L : E →L[ℝ] E) (x : E) : (r • L) x = r • L x := rfl
  simp only [map_smul,hsmul,inner_add_left,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
  rw [normalKzero_pair_normalFzero D]
  have hM (L : SmoothLapse X) :
      fderiv ℝ L.field (D.base (D.z s)) (D.base (normalFzero D s)) =
        (actualEnergy D s)⁻¹ *
          fderiv ℝ L.field (D.base (D.z s)) (D.base (actualMomentum D s)) := by
    unfold normalFzero
    rw [map_smul,map_smul]
    rfl
  have ha (L : SmoothLapse X) (r : ℝ) :
      actualEnergy D s * (r * fderiv ℝ L.field (D.base (D.z s)) (D.base (normalFzero D s))) =
        r * fderiv ℝ L.field (D.base (D.z s)) (D.base (actualMomentum D s)) := by
    rw [hM L]
    field_simp [(actualEnergy_strict D s).ne']
  rw [ha N,ha M]
  ring

noncomputable def canonicalNormalBracket (N M : SmoothLapse X) (l r : ℝ) : ℝ :=
  ∫ s in l..r, canonicalNormalBracketDensity D N M s

noncomputable def normalAmbientShift (N M : SmoothLapse X) (l r : ℝ) : ℝ :=
  ∫ s in l..r, ambientShiftNormalDensity D N M s

theorem normalBracket_weak_on_constraint (N M : SmoothLapse X) (l r : ℝ)
    (h : ∀ s ∈ uIcc l r, actualConstraint D s = 0) :
    canonicalNormalBracket D N M l r = normalAmbientShift D N M l r := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [normalBracketDensity_exact,weightedTangentRemainder,h s hs]
  ring

end SAQG.Foundation.NormalCut
