import Foundation.VariableMetricFunctional

/-! An actual common edge on a regular canonical cut. At an attached
end the unperturbed section and every varied section meet the same
junction, while exterior endpoint variations are retained. The signed
normal traction is the prior variable-metric weak-gradient coefficient,
including its local compact two-form shift. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace SAQG.Foundation.NormalCut

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

structure JoinedNormalRibbon (zJ : E) where
  cut : SmoothCanonicalCut E X
  left : ℝ
  right : ℝ
  positiveWidth : left < right
  leftMeets : Bool
  rightMeets : Bool
  leftRegistered : leftMeets = true → cut.z left = zJ
  rightRegistered : rightMeets = true → cut.z right = zJ

variable {zJ : E} {ι : Type*} [Fintype ι]

noncomputable def JoinedNormalRibbon.leftTraction (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) : E :=
  -metricNormalK D.cut G N D.left

noncomputable def JoinedNormalRibbon.rightTraction (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) : E :=
  metricNormalK D.cut G N D.right

noncomputable def JoinedNormalRibbon.attachedTraction (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) : E :=
  (if D.leftMeets then D.leftTraction G N else 0) +
    (if D.rightMeets then D.rightTraction G N else 0)

noncomputable def JoinedNormalRibbon.exteriorWork (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (u : ℝ → E) : ℝ :=
  (if D.leftMeets then 0 else ⟪D.leftTraction G N,u D.left⟫) +
    (if D.rightMeets then 0 else ⟪D.rightTraction G N,u D.right⟫)

def JoinedNormalRibbon.matchesTest (D : JoinedNormalRibbon (X := X) zJ)
    (u : ℝ → E) (w : E) : Prop :=
  (D.leftMeets = true → u D.left = w) ∧ (D.rightMeets = true → u D.right = w)

theorem JoinedNormalRibbon.matched_varied_positions (D : JoinedNormalRibbon (X := X) zJ)
    (u : ℝ → E) (w : E) (hu : D.matchesTest u w) (τ : ℝ) :
    (D.leftMeets = true → D.cut.z D.left + τ • u D.left = zJ + τ • w) ∧
      (D.rightMeets = true → D.cut.z D.right + τ • u D.right = zJ + τ • w) := by
  exact ⟨fun h => by rw [D.leftRegistered h,hu.1 h],
    fun h => by rw [D.rightRegistered h,hu.2 h]⟩

theorem JoinedNormalRibbon.split_signed_work (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (u : ℝ → E) (w : E)
    (hu : D.matchesTest u w) :
    ⟪metricNormalK D.cut G N D.right,u D.right⟫ -
      ⟪metricNormalK D.cut G N D.left,u D.left⟫ =
      ⟪D.attachedTraction G N,w⟫ + D.exteriorWork G N u := by
  unfold JoinedNormalRibbon.attachedTraction JoinedNormalRibbon.exteriorWork
  cases hL : D.leftMeets <;> cases hR : D.rightMeets <;>
    simp [hL,hR,hu.1,hu.2,JoinedNormalRibbon.leftTraction,JoinedNormalRibbon.rightTraction,
      inner_add_left] <;> ring

noncomputable def JoinedNormalRibbon.bulkVariation (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (u v : ℝ → E) : ℝ :=
  ∫ s in D.left..D.right,
    metricCanonicalNormal_q D.cut G N s (u s) + ⟪metricNormalF D.cut G N s,v s⟫

theorem JoinedNormalRibbon.full_variation (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (u v : ℝ → E) (w : E)
    (hu : ContDiff ℝ 1 u) (hv : Continuous v) (hw : D.matchesTest u w) :
    HasDerivAt (metricEnergyFunctional D.cut G N u v D.left D.right)
      (D.bulkVariation G N u v + ⟪D.attachedTraction G N,w⟫ + D.exteriorWork G N u) 0 := by
  have h := metricEnergyFunctional_weakGradient D.cut G N u v hu hv D.left D.right D.positiveWidth.le
  rw [D.split_signed_work G N u w hw] at h
  simpa only [JoinedNormalRibbon.bulkVariation,add_assoc] using h

noncomputable def JoinedNormalRibbon.affineMatchedTest (D : JoinedNormalRibbon (X := X) zJ)
    (w : E) (s : ℝ) : E :=
  (1-(s-D.left)/(D.right-D.left)) • (if D.leftMeets then w else 0) +
    ((s-D.left)/(D.right-D.left)) • (if D.rightMeets then w else 0)

theorem JoinedNormalRibbon.affineMatchedTest_smooth (D : JoinedNormalRibbon (X := X) zJ)
    (w : E) : ContDiff ℝ 1 (D.affineMatchedTest w) := by
  have h : ContDiff ℝ 1 (fun s : ℝ => (s-D.left)/(D.right-D.left)) := by
    rw [show (fun s : ℝ => (s-D.left)/(D.right-D.left)) =
      (fun s : ℝ => (s-D.left)*(D.right-D.left)⁻¹) by funext s; exact div_eq_mul_inv _ _]
    exact (contDiff_id.sub contDiff_const).mul contDiff_const
  exact (contDiff_const.sub h).smul contDiff_const |>.add (h.smul contDiff_const)

theorem JoinedNormalRibbon.affineMatchedTest_ends (D : JoinedNormalRibbon (X := X) zJ) (w : E) :
    D.affineMatchedTest w D.left = (if D.leftMeets then w else 0) ∧
      D.affineMatchedTest w D.right = (if D.rightMeets then w else 0) := by
  unfold JoinedNormalRibbon.affineMatchedTest
  have hn : D.right-D.left ≠ 0 := sub_ne_zero.mpr D.positiveWidth.ne'
  simp [hn]

theorem JoinedNormalRibbon.affineMatchedTest_matches (D : JoinedNormalRibbon (X := X) zJ)
    (w : E) : D.matchesTest (D.affineMatchedTest w) w := by
  constructor
  · intro h
    simp [(D.affineMatchedTest_ends w).1,h]
  · intro h
    simp [(D.affineMatchedTest_ends w).2,h]

theorem JoinedNormalRibbon.affineMatchedTest_exterior (D : JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (w : E) :
    D.exteriorWork G N (D.affineMatchedTest w) = 0 := by
  unfold JoinedNormalRibbon.exteriorWork
  rw [(D.affineMatchedTest_ends w).1,(D.affineMatchedTest_ends w).2]
  cases hL : D.leftMeets <;> cases hR : D.rightMeets <;> simp [hL,hR]

noncomputable def junctionAttachedTraction (D : ι → JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) : E :=
  ∑ i, (D i).attachedTraction G N

theorem finiteJoinedNormal_full_variation (D : ι → JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (u v : ι → ℝ → E) (w : E)
    (hu : ∀ i, ContDiff ℝ 1 (u i)) (hv : ∀ i, Continuous (v i))
    (hm : ∀ i, (D i).matchesTest (u i) w)
    (J : ℝ → ℝ) (J' : ℝ) (hJ : HasDerivAt J J' 0) :
    HasDerivAt (fun ε => (∑ i, metricEnergyFunctional (D i).cut G N (u i) (v i)
      (D i).left (D i).right ε) + J ε)
      ((∑ i, (D i).bulkVariation G N (u i) (v i)) +
        (⟪junctionAttachedTraction D G N,w⟫ + J') +
        ∑ i, (D i).exteriorWork G N (u i)) 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (D i).full_variation G N (u i) (v i) w (hu i) (hv i) (hm i))
  simp only [Finset.sum_add_distrib] at hsum
  rw [← sum_inner] at hsum
  have h := hsum.add hJ
  unfold junctionAttachedTraction
  convert h using 1 <;> ring

/-- Every common endpoint displacement is a genuine matched cut test
with fixed exterior ends. The mechanical traction and independent
junction/compact variation then vanish for all such tests exactly
when their covectors cancel. -/
theorem finiteJoinedNormal_boundary_stationary_iff (D : ι → JoinedNormalRibbon (X := X) zJ)
    (G : SmoothTargetMetric E) (N : SmoothLapse X) (J : E →L[ℝ] ℝ) :
    (∀ w : E, ⟪junctionAttachedTraction D G N,w⟫ + J w +
        (∑ i, (D i).exteriorWork G N ((D i).affineMatchedTest w)) = 0) ↔
    innerSL ℝ (junctionAttachedTraction D G N) + J = 0 := by
  have hExt (w : E) : (∑ i, (D i).exteriorWork G N ((D i).affineMatchedTest w)) = 0 :=
    Finset.sum_eq_zero (fun i _ => (D i).affineMatchedTest_exterior G N w)
  simp only [hExt,add_zero]
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    simpa using h w
  · intro h w
    have h' := congrArg (fun L : E →L[ℝ] ℝ => L w) h
    simpa using h'

end SAQG.Foundation.NormalCut
