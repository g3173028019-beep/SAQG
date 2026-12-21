import Gravity.MaterialSecondJets
import Gravity.QuietMaterialMark
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §9.  Product-coordinate separation of the actual registration
functional's acceleration term from the remainder. -/

open Filter Set
open scoped Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialMarkRemainder
noncomputable section
set_option maxHeartbeats 1900000
set_option linter.constructorNameAsVariable false

section Remainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficient of the first angular variation of a local first-jet mark. -/
def covectorP (M : E × E → ℝ) (z : E × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ M z).comp (ContinuousLinearMap.inr ℝ E E)

/-- Coefficient of point variation prior to applying the angular product rule. -/
def covectorS (M : E × E → ℝ) (z : E × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ M z).comp (ContinuousLinearMap.inl ℝ E E)

def covectorQ (M : E × E → ℝ) (z : ℝ → E × E) (y : ℝ) : E →L[ℝ] ℝ :=
  covectorS M (z y)-deriv (fun w => covectorP M (z w)) y

/-- No derivative of the acceleration enters the remainder. The correction
G is the lower-jet connection correction, so the ordinary second derivative
is A−G and the mixed one is its angular derivative. -/
def lowerRemainder (M : E × E → ℝ) (z : E × E) (v : E × E) (G G_y : E) : ℝ :=
  fderiv ℝ (fderiv ℝ M) z v v-covectorS M z G-covectorP M z G_y


theorem differential_angular_covector (M : E × E → ℝ) (z : ℝ→E × E) (y : ℝ)
    (hM : AnalyticAt ℝ M (z y)) (hz : AnalyticAt ℝ z y) :
    DifferentiableAt ℝ (fun w => covectorP M (z w)) y := by
  have hD : AnalyticAt ℝ (fun w => fderiv ℝ M (z w)) y := hM.fderiv.comp hz
  exact hD.differentiableAt.clm_comp (differentiableAt_const _)

theorem linearized_angular_flux (M : E × E → ℝ) (z : ℝ → E × E)
    (A : ℝ → E) (y : ℝ)
    (hP : DifferentiableAt ℝ (fun w => covectorP M (z w)) y)
    (hA : DifferentiableAt ℝ A y) :
    covectorS M (z y) (A y)+covectorP M (z y) (deriv A y)=
      covectorQ M z y (A y)+deriv (fun w => covectorP M (z w) (A w)) y := by
  rw [(hP.hasDerivAt.clm_apply hA.hasDerivAt).deriv]
  change covectorS M (z y) (A y)+covectorP M (z y) (deriv A y)=
    (covectorS M (z y) (A y)-(deriv (fun w => covectorP M (z w)) y) (A y))+
      ((deriv (fun w => covectorP M (z w)) y) (A y)+covectorP M (z y) (deriv A y))
  ring

private theorem mark_second_ordinary (M : E × E → ℝ) {j v : ℝ → E × E}
    {A : E × E} {s : ℝ} (hM : ∀ᶠ r in 𝓝 s, AnalyticAt ℝ M (j r))
    (hj : ∀ᶠ r in 𝓝 s, HasDerivAt j (v r) r) (hv : HasDerivAt v A s) :
    HasDerivAt (deriv (M ∘ j))
      (fderiv ℝ (fderiv ℝ M) (j s) (v s) (v s)+fderiv ℝ M (j s) A) s := by
  have hrow := hM.self_of_nhds.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt
    s hj.self_of_nhds
  have h := hrow.clm_apply hv
  have he : deriv (M ∘ j) =ᶠ[𝓝 s] fun r => fderiv ℝ M (j r) (v r) := by
    filter_upwards [hM,hj] with r hm hz
    exact (hm.differentiableAt.hasFDerivAt.comp_hasDerivAt r hz).deriv
  exact h.congr_of_eventuallyEq he

theorem second_jet_with_covariant_correction
    (M : E × E → ℝ) {j v : ℝ → E × E} {z : ℝ → E × E}
    {A : ℝ → E} {G G_y : E} {s y : ℝ}
    (hM : ∀ᶠ r in 𝓝 s, AnalyticAt ℝ M (j r))
    (hj : ∀ᶠ r in 𝓝 s, HasDerivAt j (v r) r)
    (hv : HasDerivAt v (A y-G,deriv A y-G_y) s)
    (hJ : j s=z y)
    (hP : DifferentiableAt ℝ (fun w => covectorP M (z w)) y)
    (hA : DifferentiableAt ℝ A y) :
    HasDerivAt (deriv (M ∘ j))
      (covectorQ M z y (A y)+deriv (fun w => covectorP M (z w) (A w)) y+
        lowerRemainder M (z y) (v s) G G_y) s := by
  have h := mark_second_ordinary M hM hj hv
  rw [hJ] at h
  have hs : (A y-G,deriv A y-G_y)=
      (A y-G,0)+(0,deriv A y-G_y) := by simp
  rw [hs,map_add] at h
  change HasDerivAt (deriv (M ∘ j))
    (fderiv ℝ (fderiv ℝ M) (z y) (v s) (v s)+
      (covectorS M (z y) (A y-G)+covectorP M (z y) (deriv A y-G_y))) s at h
  rw [map_sub,map_sub] at h
  unfold lowerRemainder
  rw [←linearized_angular_flux M z A y hP hA]
  convert h using 1
  ring

end Remainder

section ActualMark

open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference
open scoped Matrix.Norms.Operator

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Literal mark pulled back to local polar and registered compact variables.
Its second input is the actual angular tangent, not an independent angular
speed coefficient. -/
def actualJetMark (κ B₀ : ℝ) (r φ height : H→ℝ) (U C : H→M3)
    (j : H × H) : ℝ :=
  (r j.1)^2*(fderiv ℝ φ j.1 j.2)/2-B₀^2/2-
    height j.1*Real.sqrt (normSq κ (lieRate U C j.2 j.1))

theorem actual_jet_mark_is_determinant (κ B₀ : ℝ) (r φ height : H→ℝ) (U C : H→M3)
    {u : ℝ→H} {v : H} {y : ℝ} (hu : HasDerivAt u v y)
    (hr : DifferentiableAt ℝ r (u y)) (hφ : DifferentiableAt ℝ φ (u y)) :
    actualJetMark κ B₀ r φ height U C (u y,v)=
      let X := fun t => r (u t)*Real.cos (φ (u t))
      let Y := fun t => r (u t)*Real.sin (φ (u t))
      (X y*deriv Y y-Y y*deriv X y)/2-B₀^2/2-
        height (u y)*Real.sqrt (normSq κ (lieRate U C v (u y))) := by
  have hreal := true_polar_area_rate (hr.hasFDerivAt.comp_hasDerivAt y hu)
    (hφ.hasFDerivAt.comp_hasDerivAt y hu)
  dsimp [actualJetMark] at hreal ⊢
  rw [hreal]

private def traceWeight (κ : ℝ) : M3 →L[ℝ] ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

private theorem traceWeight_apply (κ : ℝ) (X : M3) : traceWeight κ X=-κ*X.trace.re := rfl

private theorem bounded_eval_analytic {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : (E→L[ℝ]F) × E) :
    AnalyticAt ℝ (fun p : (E→L[ℝ]F) × E => p.1 p.2) x :=
  isBoundedBilinearMap_apply.toContinuousLinearMap.analyticAt_bilinear x

theorem actual_jet_mark_analytic (κ B₀ : ℝ) (r φ height : H→ℝ) (U C : H→M3)
    (j : H × H) (hr : AnalyticAt ℝ r j.1) (hφ : AnalyticAt ℝ φ j.1)
    (hh : AnalyticAt ℝ height j.1) (hU : AnalyticAt ℝ U j.1)
    (hC : AnalyticAt ℝ C j.1)
    (hpos : 0<normSq κ (lieRate U C j.2 j.1)) :
    AnalyticAt ℝ (actualJetMark κ B₀ r φ height U C) j := by
  have hph : AnalyticAt ℝ (fun w : H × H => fderiv ℝ φ w.1 w.2) j :=
    (bounded_eval_analytic _).comp ((hφ.fderiv.comp analyticAt_fst).prod analyticAt_snd)
  have hv : AnalyticAt ℝ (fun w : H × H => fderiv ℝ U w.1 w.2) j := by
    exact (bounded_eval_analytic _).comp ((hU.fderiv.comp analyticAt_fst).prod analyticAt_snd)
  have hJ : AnalyticAt ℝ (fun w : H × H=>lieRate U C w.2 w.1) j :=
    (hC.comp analyticAt_fst).mul hv
  have h2 : AnalyticAt ℝ (fun w : H × H=>normSq κ (lieRate U C w.2 w.1)) j := by
    have hg := ((traceWeight κ).analyticAt _).comp (hJ.mul hJ)
    change AnalyticAt ℝ (fun w : H × H =>
      traceWeight κ (lieRate U C w.2 w.1*lieRate U C w.2 w.1)) j at hg
    simpa only [traceWeight_apply,normSq,pair] using hg
  have hl : AnalyticAt ℝ (fun w : H × H =>
      Real.sqrt (normSq κ (lieRate U C w.2 w.1))) j :=
    AnalyticAt.comp (f:=fun w : H × H => normSq κ (lieRate U C w.2 w.1))
      (positive_sqrt_analytic _ hpos) h2
  have hp : AnalyticAt ℝ (fun w : H × H => (r w.1)^2*(fderiv ℝ φ w.1 w.2)/2) j :=
    (((hr.comp analyticAt_fst).pow 2).mul hph).div_const
  exact (hp.sub analyticAt_const).sub ((hh.comp analyticAt_fst).mul hl)

/-- Eq. (lift:mark) has exactly the stated principal registration term for
the literal moving mark; only connection and Hessian terms remain below
second order in the distinguished direction. -/
theorem actual_registration_second_order
    (κ B₀ : ℝ) (r φ height : H→ℝ) (U C : H→M3)
    {j v : ℝ → H × H} {z : ℝ → H × H} {A : ℝ → H}
    {G G_y : H} {s y : ℝ}
    (hAnalytic : ∀ᶠ l in 𝓝 s, AnalyticAt ℝ r (j l).1 ∧ AnalyticAt ℝ φ (j l).1 ∧
      AnalyticAt ℝ height (j l).1 ∧ AnalyticAt ℝ U (j l).1 ∧ AnalyticAt ℝ C (j l).1 ∧
      0<normSq κ (lieRate U C (j l).2 (j l).1))
    (hj : ∀ᶠ l in 𝓝 s, HasDerivAt j (v l) l)
    (hv : HasDerivAt v (A y-G,deriv A y-G_y) s)
    (hJ : j s=z y)
    (hP : DifferentiableAt ℝ (fun w => covectorP (actualJetMark κ B₀ r φ height U C) (z w)) y)
    (hA : DifferentiableAt ℝ A y) :
    let M := actualJetMark κ B₀ r φ height U C
    HasDerivAt (deriv (M ∘ j))
      (covectorQ M z y (A y)+deriv (fun w => covectorP M (z w) (A w)) y+
        lowerRemainder M (z y) (v s) G G_y) s := by
  dsimp only
  apply second_jet_with_covariant_correction _ _ hj hv hJ hP hA
  filter_upwards [hAnalytic] with l h
  exact actual_jet_mark_analytic κ B₀ r φ height U C (j l)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

end ActualMark


section SourceHeight

open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank (phase)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference

private theorem t3_phase_diagonal (y : ℝ) :
    E t3 y = Matrix.diagonal ![phase y,phase (-y),1] := by
  rw [t3,E_diagonal]
  congr 1
  funext i
  fin_cases i
  · change Complex.exp ((y:ℂ)*(Complex.I/2))=phase y
    unfold phase
    push_cast
    ring
  · change Complex.exp ((y:ℂ)*(-Complex.I/2))=phase (-y)
    unfold phase
    push_cast
    ring
  · simp

theorem actual_moving_block_im (α θ χ : ℝ) :
    (G (α+χ) θ (α-χ) 0 1).im=Real.sin (θ/2)*Real.sin χ := by
  have hphase : phase (α+χ)*phase (-(α-χ))=Complex.exp ((χ:ℂ)*Complex.I) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : G (α+χ) θ (α-χ) 0 1=
      (Real.sin (θ/2):ℂ)*Complex.exp ((χ:ℂ)*Complex.I) := by
    rw [G,t3_phase_diagonal,t3_phase_diagonal,t2_rotation]
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change phase (α+χ)*(Real.sin (θ/2):ℂ)*phase (-(α-χ))=_
    rw [mul_comm (phase (α+χ)),mul_assoc,hphase]
  rw [hm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
    zero_add,add_zero]

/-- Read out the extended arc coordinate (not the Cartesian laboratory L)
from the actual field's boost variables, and the phase from its full block. -/
def literalMovingHeight (p : ChartParameters) (q : MovingInput) : ℝ :=
  let L₀ := -Real.sinh p.η*(tSource p q+q.2 0)+
    Real.cosh p.η*(arcSource p q+q.2 1)
  let Zc := centralSource p q+q.2 9
  let zbar := axialSource p q+q.2 10
  let θ := p.θ+q.2 11
  let χ := q.2 12
  (-p.a*L₀+p.a*p.b*zbar-Zc)/Real.sqrt 2+
    Real.sqrt (2*p.κ)*(G (p.k*zbar+χ) θ (p.k*zbar-χ) 0 1).im

def heightOffset (p : ChartParameters) (q : MovingInput) : ℝ :=
  (-p.a*(-Real.sinh p.η*q.2 0+Real.cosh p.η*q.2 1)+p.a*p.b*q.2 10-q.2 9)/Real.sqrt 2+
    Real.sqrt (2*p.κ)*Real.sin ((p.θ+q.2 11)/2)*Real.sin (q.2 12)

theorem actual_source_height_reduced (p : ChartParameters) (q : MovingInput)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) :
    literalMovingHeight p q=f p.S0 p.d (cx q)+heightOffset p q := by
  dsimp [literalMovingHeight,heightOffset]
  rw [actual_moving_block_im]
  let F := (f p.S0 p.d (cx q)+Z p.S0 p.d (cx q))/Real.sqrt 2
  let L := p.b*cz q-p.a*F
  have hl : -Real.sinh p.η*(tSource p q+q.2 0)+
      Real.cosh p.η*(arcSource p q+q.2 1)=
        L+(-Real.sinh p.η*q.2 0+Real.cosh p.η*q.2 1) := by
    unfold tSource arcSource L F
    linear_combination
      (p.b*cz q-p.a*((f p.S0 p.d (cx q)+Z p.S0 p.d (cx q))/Real.sqrt 2))*
        Real.cosh_sq_sub_sinh_sq p.η
  rw [hl]
  have hh := quiet_fAct p.a p.b (cz q) (f p.S0 p.d (cx q)) (Z p.S0 p.d (cx q)) ha hab
  change (-p.a*L+p.a*p.b*axialSource p q-centralSource p q)/Real.sqrt 2=
      f p.S0 p.d (cx q) at hh
  rw [←hh]
  ring

private theorem coordinateX_analytic (q : MovingInput) : AnalyticAt ℝ cx q :=
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
private theorem coordinateY_analytic (q : MovingInput) : AnalyticAt ℝ cy q :=
  analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst))
private theorem scalarOffset_analytic (q : MovingInput) (i : Fin 13) :
    AnalyticAt ℝ (fun r : MovingInput => r.2 i) q :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) i).analyticAt _).comp analyticAt_snd

theorem actual_source_height_analytic (p : ChartParameters) (q : MovingInput)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1)
    (hB : 0<S p.S0 (cx q)^2-p.d^2) :
    AnalyticAt ℝ (literalMovingHeight p) q := by
  have he : literalMovingHeight p =
      fun u => f p.S0 p.d (cx u)+heightOffset p u := by
    funext u
    exact actual_source_height_reduced p u ha hab
  rw [he]
  have hb := real_meridian_B_analytic p.S0 p.d (cx q) hB
  have hF : AnalyticAt ℝ (fun u => f p.S0 p.d (cx u)) q := by
    exact (((hb.pow 2).sub analyticAt_const).div_const).comp (coordinateX_analytic q)
  unfold heightOffset
  have hL : AnalyticAt ℝ (fun u : MovingInput => -Real.sinh p.η*u.2 0+
      Real.cosh p.η*u.2 1) q :=
    (analyticAt_const.mul (scalarOffset_analytic q 0)).add
      (analyticAt_const.mul (scalarOffset_analytic q 1))
  have hZ : AnalyticAt ℝ (fun u : MovingInput => -p.a*
      (-Real.sinh p.η*u.2 0+Real.cosh p.η*u.2 1)+p.a*p.b*u.2 10-u.2 9) q :=
    ((analyticAt_const.mul hL).add (analyticAt_const.mul (scalarOffset_analytic q 10))).sub
      (scalarOffset_analytic q 9)
  have hθ : AnalyticAt ℝ (fun u : MovingInput => (p.θ+u.2 11)/2) q :=
    (analyticAt_const.add (scalarOffset_analytic q 11)).div_const
  have hχ := Real.analyticAt_sin.comp (scalarOffset_analytic q 12)
  exact hF.add (hZ.div_const |>.add
    ((analyticAt_const.mul (Real.analyticAt_sin.comp hθ)).mul hχ))

end SourceHeight

section SourceMark

open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference

def movingRadius (p : ChartParameters) (q : MovingInput) : ℝ := B p.S0 p.d (cx q)+q.2 3
def movingAzimuth (q : MovingInput) : ℝ := cy q+q.2 4
def movingU (p : ChartParameters) (q : MovingInput) : M3 :=
  (movingActualField p q).2.2.2.2.2
def movingInv (p : ChartParameters) (q : MovingInput) : M3 :=
  movingCompactInv p.κ p.k (cy q) (offOffset q)
    (centralSource p q+q.2 9) (axialSource p q+q.2 10) (p.θ+q.2 11) (q.2 12)

theorem moving_actual_inverse (p : ChartParameters) (q : MovingInput) :
    movingInv p q*movingU p q=1 := by
  exact exact_moving_compact_inverse p.κ p.k (cy q) (offOffset q) _ _ _ _

/-- Genuine angular local mark of the checked moving forward field, on
the positive square-root branch of its actual compact angular norm. -/
def movingActualMark (p : ChartParameters) : MovingInput × MovingInput → ℝ :=
  actualJetMark p.κ (B p.S0 p.d 0) (movingRadius p) movingAzimuth
    (literalMovingHeight p) (movingU p) (movingInv p)

end SourceMark

#print axioms actual_moving_block_im
#print axioms actual_source_height_reduced
#print axioms actual_source_height_analytic
#print axioms moving_actual_inverse
#print axioms differential_angular_covector
#print axioms linearized_angular_flux
#print axioms second_jet_with_covariant_correction
#print axioms actual_jet_mark_is_determinant
#print axioms actual_jet_mark_analytic
#print axioms actual_registration_second_order

end
end SAQG.Sections.Gravity.MaterialMarkRemainder

