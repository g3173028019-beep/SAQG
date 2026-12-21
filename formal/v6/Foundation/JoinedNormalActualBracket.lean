import Foundation.JunctionLocalMass

/-! Source §3, lines 554–569: actual first variations of the joined
loaded ribbon–mass normal generators. The common-velocity hypothesis
says the canonical vector is tangent to the matched cut phase space.
The two lapse products in the signed attached traction and the real
exterior endpoint work are retained until antisymmetrization. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} [Fintype ι] {zJ : E}

noncomputable section

def joinedLapseVelocity (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X)
    (pJ : E) (N : SmoothLapse X) : E :=
  N.field (base zJ) • junctionMassVelocity G Mass zJ pJ

def actualJoinedPositionCurve (D : ι→JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X) (pJ : E)
    (N L : SmoothLapse X) (τ : ℝ) : ℝ :=
  (∑ i, metricEnergyFunctional (D i).cut G N (metricNormalF (D i).cut G L) (fun _=>0)
    (D i).left (D i).right τ) +
    junctionMassDensity G Mass base N (zJ+τ • joinedLapseVelocity (zJ:=zJ) G Mass base pJ L) pJ

def actualJoinedNormalBracket (D : ι→JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X) (pJ : E) (N L : SmoothLapse X) : ℝ :=
  deriv (actualJoinedPositionCurve D G Mass base pJ N L) 0 -
    deriv (actualJoinedPositionCurve D G Mass base pJ L N) 0

theorem metricNormalF_one (D : SmoothCanonicalCut E X) (G : SmoothTargetMetric E) (N : SmoothLapse X) :
    ContDiff ℝ 1 (metricNormalF D G N) :=
  (smear_contDiff_one D N).smul (metricFzero_contDiff_one D G)

theorem canonicalNormalDirectional_cont (D : SmoothCanonicalCut E X) (G : SmoothTargetMetric E)
    (N : SmoothLapse X) (u : ℝ→E) (hu : Continuous u) :
    Continuous (fun s=>metricCanonicalNormal_q D G N s (u s)) := by
  have h : ContinuousOn (fun s=>metricJetVariation G D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) (u s) 0 0) univ :=
    metricJetVariation_continuousOn D G N D.z_smooth.continuous.continuousOn
      (tangent_contDiff_one D).continuous.continuousOn D.p_smooth.continuous.continuousOn
      hu.continuousOn continuousOn_const continuousOn_const
      (fun s _=>variedMetricRad_pos D G s)
  have R : Continuous (fun s=>metricJetR G D.tension D.potential D.base N.field
      (D.z s) (actualTangent D s) (D.pCan s) (u s)) := by
    simpa [metricJetVariation,continuousOn_univ] using h
  exact R.sub (((metricNormalK_contDiff_one D G N).continuous_deriv_one).inner hu)

theorem actual_joined_position_derivative (D : ι→JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X) (pJ : E)
    (N L : SmoothLapse X) (hM : DifferentiableAt ℝ Mass zJ)
    (hR : 0<junctionMassRad G Mass zJ pJ)
    (hMch : ∀ i,(D i).matchesTest (metricNormalF (D i).cut G L)
      (joinedLapseVelocity (zJ:=zJ) G Mass base pJ L)) :
    HasDerivAt (actualJoinedPositionCurve D G Mass base pJ N L)
      ((∑ i,∫ s in (D i).left..(D i).right,
        metricCanonicalNormal_q (D i).cut G N s (metricNormalF (D i).cut G L s)) +
       (⟪junctionAttachedTraction D G N,joinedLapseVelocity (zJ:=zJ) G Mass base pJ L⟫+
          junctionMassPosition G Mass base N zJ pJ (joinedLapseVelocity (zJ:=zJ) G Mass base pJ L)) +
       ∑ i,(D i).exteriorWork G N (metricNormalF (D i).cut G L)) 0 := by
  have h := finiteJoinedNormal_actual_mass_variation D G N Mass base pJ
    (joinedLapseVelocity (zJ:=zJ) G Mass base pJ L) 0
    (fun i=>metricNormalF (D i).cut G L) (fun _ _=>0)
    (fun i=>metricNormalF_one (D i).cut G L) (fun _=>continuous_const) hMch hM hR
  unfold actualJoinedPositionCurve
  simpa [JoinedNormalRibbon.bulkVariation,junctionMassPosition] using h

theorem actual_joined_attached_antisym_zero (D : ι→JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X) (pJ : E)
    (N L : SmoothLapse X) (hBase : ∀ i,(D i).cut.base zJ=base zJ) :
    ⟪junctionAttachedTraction D G N,joinedLapseVelocity (zJ:=zJ) G Mass base pJ L⟫=
      ⟪junctionAttachedTraction D G L,joinedLapseVelocity (zJ:=zJ) G Mass base pJ N⟫ := by
  unfold junctionAttachedTraction joinedLapseVelocity
  rw [sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [(D i).attachedTraction_factor_commonLapse G N _ (hBase i),
    (D i).attachedTraction_factor_commonLapse G L _ (hBase i)]
  simp only [real_inner_smul_left,real_inner_smul_right]
  ring

theorem actual_joined_exterior_antisym_zero (D : JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (N L : SmoothLapse X) :
    D.exteriorWork G N (metricNormalF D.cut G L)=
      D.exteriorWork G L (metricNormalF D.cut G N) := by
  have W (s : ℝ) : ⟪metricNormalK D.cut G N s,metricNormalF D.cut G L s⟫=
      ⟪metricNormalK D.cut G L s,metricNormalF D.cut G N s⟫ := by
    unfold metricNormalK metricNormalF
    simp only [real_inner_smul_left,real_inner_smul_right]
    ring
  unfold JoinedNormalRibbon.exteriorWork JoinedNormalRibbon.leftTraction JoinedNormalRibbon.rightTraction
  simp only [inner_neg_left,W]

theorem original_actual_joined_normal_bracket (D : ι→JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X) (pJ : E)
    (N L : SmoothLapse X) (hM : DifferentiableAt ℝ Mass zJ)
    (hR : 0<junctionMassRad G Mass zJ pJ)
    (hBase : ∀ i,(D i).cut.base zJ=base zJ)
    (hNMatch : ∀ i,(D i).matchesTest (metricNormalF (D i).cut G N)
      (joinedLapseVelocity (zJ:=zJ) G Mass base pJ N))
    (hLMatch : ∀ i,(D i).matchesTest (metricNormalF (D i).cut G L)
      (joinedLapseVelocity (zJ:=zJ) G Mass base pJ L)) :
    actualJoinedNormalBracket D G Mass base pJ N L =
      (∑ i, metricNormalBracket (D i).cut G N L (D i).left (D i).right) +
        (L.field (base zJ)*fderiv ℝ N.field (base zJ) (base (G.raise zJ pJ))-
         N.field (base zJ)*fderiv ℝ L.field (base zJ) (base (G.raise zJ pJ))) := by
  let A (i : ι) (U V : SmoothLapse X) :=
    ∫ s in (D i).left..(D i).right,
      metricCanonicalNormal_q (D i).cut G U s (metricNormalF (D i).cut G V s)
  have Aeq (i : ι) : A i N L-A i L N=
      metricNormalBracket (D i).cut G N L (D i).left (D i).right := by
    unfold A metricNormalBracket metricNormalBracketDensity
    rw [intervalIntegral.integral_sub
      ((canonicalNormalDirectional_cont (D i).cut G N _ (metricNormalF_one (D i).cut G L).continuous).intervalIntegrable _ _)
      ((canonicalNormalDirectional_cont (D i).cut G L _ (metricNormalF_one (D i).cut G N).continuous).intervalIntegrable _ _)]
  have EX : (∑ i,(D i).exteriorWork G N (metricNormalF (D i).cut G L))=
      ∑ i,(D i).exteriorWork G L (metricNormalF (D i).cut G N) :=
    Finset.sum_congr rfl (fun i _=>actual_joined_exterior_antisym_zero (D i) G N L)
  have Bexpr : (∑ i, metricNormalBracket (D i).cut G N L (D i).left (D i).right)=
      (∑ i,A i N L)-(∑ i,A i L N) := by
    simp_rw [←Aeq,Finset.sum_sub_distrib]
  unfold actualJoinedNormalBracket
  rw [(actual_joined_position_derivative D G Mass base pJ N L hM hR hLMatch).deriv,
    (actual_joined_position_derivative D G Mass base pJ L N hM hR hNMatch).deriv,
    actual_joined_attached_antisym_zero D G Mass base pJ N L hBase,EX,Bexpr,
    ←junctionMassBracket G Mass base N L zJ pJ hR]
  unfold A joinedLapseVelocity
  ring

theorem original_actual_joined_normal_bracket_weak (D : ι→JoinedNormalRibbon (X:=X) zJ)
    (G : SmoothTargetMetric E) (Mass : E→ℝ) (base : E→L[ℝ]X) (pJ : E)
    (N L : SmoothLapse X) (hM : DifferentiableAt ℝ Mass zJ)
    (hR : 0<junctionMassRad G Mass zJ pJ)
    (hBase : ∀ i,(D i).cut.base zJ=base zJ)
    (hNMatch : ∀ i,(D i).matchesTest (metricNormalF (D i).cut G N)
      (joinedLapseVelocity (zJ:=zJ) G Mass base pJ N))
    (hLMatch : ∀ i,(D i).matchesTest (metricNormalF (D i).cut G L)
      (joinedLapseVelocity (zJ:=zJ) G Mass base pJ L))
    (hC : ∀ i s, s∈uIcc (D i).left (D i).right → actualConstraint (D i).cut s=0) :
    actualJoinedNormalBracket D G Mass base pJ N L =
      (∑ i,∫ s in (D i).left..(D i).right,metricAmbientShiftDensity (D i).cut G N L s) +
        (L.field (base zJ)*fderiv ℝ N.field (base zJ) (base (G.raise zJ pJ))-
         N.field (base zJ)*fderiv ℝ L.field (base zJ) (base (G.raise zJ pJ))) := by
  rw [original_actual_joined_normal_bracket D G Mass base pJ N L hM hR hBase hNMatch hLMatch]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>metricNormalBracket_weak_on_constraint
    (D i).cut G N L (D i).left (D i).right (hC i))

#print axioms actual_joined_position_derivative
#print axioms actual_joined_attached_antisym_zero
#print axioms original_actual_joined_normal_bracket
#print axioms original_actual_joined_normal_bracket_weak
end
end SAQG.Foundation.NormalCut
