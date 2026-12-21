import Gravity.MaterialMarkAcceleration

/-! Actual §9 product-target connection: laboratory signature (-++++),
and the left-logarithmic compact trace connection. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

abbrev Laboratory := Fin 5 → ℝ
abbrev Tangent := Laboratory × M3

/-- Cartesian Lorentz pairing; the four spatial entries are laboratory
longitudinal, half-width, and the two true polar-plane coordinates. -/
def laboratoryPair (X Y : Laboratory) : ℝ :=
  -(X 0*Y 0)+X 1*Y 1+X 2*Y 2+X 3*Y 3+X 4*Y 4

def targetPair (κ : ℝ) (X Y : Tangent) : ℝ :=
  laboratoryPair X.1 Y.1+pair κ X.2 Y.2

theorem targetPair_symm (κ : ℝ) (X Y : Tangent) :
    targetPair κ X Y=targetPair κ Y X := by
  unfold targetPair laboratoryPair pair
  rw [Matrix.trace_mul_comm X.2 Y.2]
  ring

theorem targetPair_add_left (κ : ℝ) (X Y Z : Tangent) :
    targetPair κ (X+Y) Z=targetPair κ X Z+targetPair κ Y Z := by
  have h : ((X.2+Y.2)*Z.2).trace.re=(X.2*Z.2).trace.re+(Y.2*Z.2).trace.re := by
    rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  unfold targetPair laboratoryPair pair
  change (-( (X.1 0+Y.1 0)*Z.1 0)+(X.1 1+Y.1 1)*Z.1 1+
      (X.1 2+Y.1 2)*Z.1 2+(X.1 3+Y.1 3)*Z.1 3+(X.1 4+Y.1 4)*Z.1 4)+
      -κ*((X.2+Y.2)*Z.2).trace.re=_
  rw [h]
  ring

theorem targetPair_add_right (κ : ℝ) (X Y Z : Tangent) :
    targetPair κ X (Y+Z)=targetPair κ X Y+targetPair κ X Z := by
  rw [targetPair_symm κ X, targetPair_add_left]
  rw [targetPair_symm κ X Y,targetPair_symm κ X Z]

private theorem along_straight {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x u : H) :
    HasDerivAt (straight x u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  change HasDerivAt (straight x u) (1 • u) 0 at h
  simpa only [one_smul] using h

section Covariant

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def AnalyticTangent (W : H → Tangent) (x : H) : Prop :=
  (∀ i, AnalyticAt ℝ (fun q => (W q).1 i) x) ∧ AnalyticAt ℝ (fun q => (W q).2) x

def targetVelocity (F : H → Laboratory) (U C : H → M3) (u : H) (x : H) : Tangent :=
  ((fun i => fderiv ℝ (fun q => F q i) x u),lieRate U C u x)

def covariant (U C : H→M3) (W : H→Tangent) (u : H) (x : H) : Tangent :=
  ((fun i => fderiv ℝ (fun q => (W q).1 i) x u),
   compactCovRate (lieRate U C u x) (W x).2 (fderiv ℝ (fun q => (W q).2) x u))

def secondForm (F : H→Laboratory) (U C : H→M3) (u v : H) (x : H) : Tangent :=
  covariant U C (targetVelocity F U C v) u x

private theorem directional_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : H→E} {x : H} (h : AnalyticAt ℝ f x) (u : H) :
    AnalyticAt ℝ (fun q => fderiv ℝ f q u) x := by
  let ev : (H→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.applyₗ E (RingHom.id ℝ) u
  exact (ev.analyticAt (fderiv ℝ f x)).comp h.fderiv

theorem lieRate_analytic {U C : H→M3} {x : H}
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x) (u : H) :
    AnalyticAt ℝ (lieRate U C u) x :=
  hC.mul (directional_analytic (E:=M3) hU u)

theorem targetVelocity_analytic {F : H→Laboratory} {U C : H→M3} {x : H}
    (hF : ∀ i, AnalyticAt ℝ (fun q => F q i) x)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x) (u : H) :
    AnalyticTangent (targetVelocity F U C u) x :=
  ⟨fun i => directional_analytic (E:=ℝ) (hF i) u,lieRate_analytic hU hC u⟩

theorem covariant_analytic {U C : H→M3} {W : H→Tangent} {x : H}
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x) (hW : AnalyticTangent W x) (u : H) :
    AnalyticTangent (covariant U C W u) x := by
  refine ⟨fun i => directional_analytic (E:=ℝ) (hW.1 i) u,?_⟩
  have hJ := lieRate_analytic hU hC u
  have hbr := (hJ.mul hW.2).sub (hW.2.mul hJ)
  exact (directional_analytic (E:=M3) hW.2 u).add
    ((analyticAt_const : AnalyticAt ℝ (fun _ : H => (1/2:ℝ)) x).smul hbr)

theorem secondForm_analytic {F : H→Laboratory} {U C : H→M3} {x : H}
    (hF : ∀ i, AnalyticAt ℝ (fun q => F q i) x)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x) (u v : H) :
    AnalyticTangent (secondForm F U C u v) x :=
  covariant_analytic hU hC (targetVelocity_analytic hF hU hC v) u

theorem raised_connection_torsion_free {F : H→Laboratory} {U C : H→M3} {x : H}
    (hF : ∀ i, AnalyticAt ℝ (fun q => F q i) x)
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x)
    (hInv : ∀ᶠ q in 𝓝 x, C q*U q=1) (u v : H) :
    secondForm F U C u v x=secondForm F U C v u x := by
  apply Prod.ext
  · funext i
    have h : ContDiffAt ℝ ω (fun q => F q i) x := (hF i).contDiffAt
    have hsymm := h.isSymmSndFDerivAt_of_omega.eq u v
    let ev (w : H) : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) w
    have he (w w' : H) : fderiv ℝ (fun q => fderiv ℝ (fun x => F x i) q w) x w' =
        fderiv ℝ (fderiv ℝ (fun q => F q i)) x w' w := by
      have hD := (hF i).fderiv.differentiableAt.hasFDerivAt
      have hE := (ev w).hasFDerivAt.comp x hD
      exact congrArg (fun L : H→L[ℝ]ℝ => L w') hE.fderiv
    change fderiv ℝ (fun q => fderiv ℝ (fun x => F x i) q v) x u =
      fderiv ℝ (fun q => fderiv ℝ (fun x => F x i) q u) x v
    rw [he,he,hsymm]
  · have hLog (w w' : H) :
      fderiv ℝ (lieRate U C w') x w = mixedLogRate U C w w' x := by
      have hL := (lieRate_analytic hU hC w').differentiableAt.hasFDerivAt
      exact (hL.comp_hasDerivAt_of_eq 0 (along_straight x w) (by simp [straight])).deriv.symm
    change compactCovRate (lieRate U C u x) (lieRate U C v x) (fderiv ℝ (lieRate U C v) x u)=
      compactCovRate (lieRate U C v x) (lieRate U C u x) (fderiv ℝ (lieRate U C u) x v)
    rw [hLog,hLog]
    exact actual_compact_torsion_free U C x u v hU hC hInv

theorem ordinary_laboratory_pair_derivative (κ : ℝ)
    {X Y : ℝ→Tangent} {s : ℝ} {X₁ Y₁ : Tangent} {J : M3}
    (hX : ∀ i, HasDerivAt (fun t => (X t).1 i) (X₁.1 i) s)
    (hY : ∀ i, HasDerivAt (fun t => (Y t).1 i) (Y₁.1 i) s)
    (hXc : HasDerivAt (fun t => (X t).2) (X₁.2-(1/2:ℝ) • bracket J (X s).2) s)
    (hYc : HasDerivAt (fun t => (Y t).2) (Y₁.2-(1/2:ℝ) • bracket J (Y s).2) s) :
    HasDerivAt (fun t => targetPair κ (X t) (Y t))
      (targetPair κ X₁ (Y s)+targetPair κ (X s) Y₁) s := by
  have hf := (((((hX 0).fun_mul (hY 0)).neg.fun_add
    ((hX 1).fun_mul (hY 1))).fun_add ((hX 2).fun_mul (hY 2))).fun_add
    ((hX 3).fun_mul (hY 3))).fun_add ((hX 4).fun_mul (hY 4))
  have hc := actual_compact_metric_compatibility κ hXc hYc
  have h := hf.fun_add hc
  change HasDerivAt (fun t => targetPair κ (X t) (Y t)) _ s at h
  convert h using 1
  unfold targetPair laboratoryPair
  ring

/-- Metric compatibility along the actual laboratory/compact field variation,
with no imposed Gram datum. -/
theorem target_covariant_metric_compatible (κ : ℝ) {U C : H→M3}
    {X Y : H→Tangent} {x : H} (hX : AnalyticTangent X x)
    (hY : AnalyticTangent Y x) (u : H) :
    HasDerivAt (fun t => targetPair κ (X (straight x u t)) (Y (straight x u t)))
      (targetPair κ (covariant U C X u x) (Y x)+targetPair κ (X x) (covariant U C Y u x)) 0 := by
  have hf (W : H→Tangent) (hW : AnalyticTangent W x) (i : Fin 5) :
      HasDerivAt (fun t => (W (straight x u t)).1 i) ((covariant U C W u x).1 i) 0 :=
    (hW.1 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (along_straight x u) (by simp [straight])
  have hc (W : H→Tangent) (hW : AnalyticTangent W x) :
      HasDerivAt (fun t => (W (straight x u t)).2)
        ((covariant U C W u x).2-(1/2:ℝ) • bracket (lieRate U C u x)
          (W (straight x u 0)).2) 0 := by
    have hs := hW.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (along_straight x u) (by simp [straight])
    have hr : (covariant U C W u x).2-(1/2:ℝ) • bracket (lieRate U C u x)
        (W (straight x u 0)).2=fderiv ℝ (fun q => (W q).2) x u := by
      change (fderiv ℝ (fun q => (W q).2) x u+(1/2:ℝ) •
        bracket (lieRate U C u x) (W x).2)-(1/2:ℝ) • bracket (lieRate U C u x)
          (W (straight x u 0)).2=_
      simp only [straight,zero_smul,add_zero,add_sub_cancel_right]
    rw [hr]
    exact hs
  have h := ordinary_laboratory_pair_derivative κ (hf X hX) (hf Y hY) (hc X hX) (hc Y hY)
  simpa only [straight,zero_smul,add_zero] using h

end Covariant

/-- Concrete Cartesian factors, not chart-parameter metric coefficients. -/
def movingLaboratory (p : ChartParameters) (q : MovingInput) : Laboratory :=
  let X := movingActualField p q
  ![X.1,X.2.1,X.2.2.1,X.2.2.2.1,X.2.2.2.2.1]

#print axioms raised_connection_torsion_free
#print axioms target_covariant_metric_compatible
#print axioms secondForm_analytic

end
end SAQG.Sections.Gravity.MaterialGramConnection

