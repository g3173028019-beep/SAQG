import Gravity.MaterialQuietMarkRows

/-! The exact Q readout at the quiet equator in the actual offset basis.
P is constant along this reference circle; the point readout is the
actual polar radius and registered height derivative. -/
open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 1500
set_option linter.constructorNameAsVariable false

def heightLinearOffset (p : ChartParameters) (v : FieldOffsets) : ℝ :=
  (-p.a*(-Real.sinh p.η*v 0+Real.cosh p.η*v 1)+p.a*p.b*v 10-v 9)/Real.sqrt 2

def quietHeightRate (p : ChartParameters) (v : FieldOffsets) : ℝ :=
  heightLinearOffset p v+Real.sqrt (2*p.κ)*Real.sin (p.θ/2)*v 12

theorem quiet_source_height_offset_deriv (p : ChartParameters) (y : ℝ) (v : FieldOffsets)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) :
    HasDerivAt (fun t => literalMovingHeight p (quietOffsets (equatorPoint y).1 v t))
      (quietHeightRate p v) 0 := by
  have he :
      (fun t => literalMovingHeight p (quietOffsets (equatorPoint y).1 v t))=
        fun t => t*heightLinearOffset p v+
          Real.sqrt (2*p.κ)*Real.sin ((p.θ+t*v 11)/2)*Real.sin (t*v 12) := by
    funext t
    rw [actual_source_height_reduced _ _ ha hab]
    simp [quietOffsets,equatorPoint,cx,heightOffset,heightLinearOffset,f]
    ring
  have hθ := (((hasDerivAt_id (0:ℝ)).mul_const (v 11)).const_add p.θ).div_const 2
  have hχ := (hasDerivAt_id (0:ℝ)).mul_const (v 12)
  have h := ((hasDerivAt_id (0:ℝ)).mul_const (heightLinearOffset p v)).fun_add
    ((hθ.sin.const_mul (Real.sqrt (2*p.κ))).fun_mul hχ.sin)
  rw [he]
  change HasDerivAt (fun t => t*heightLinearOffset p v+
    Real.sqrt (2*p.κ)*Real.sin ((p.θ+t*v 11)/2)*Real.sin (t*v 12)) _ 0 at h
  simpa [id_eq,quietHeightRate] using h

attribute [local irreducible] movingU movingInv movingLaboratory movingActualMark literalMovingHeight

private def angularLength (p : ChartParameters) (q : MovingInput) : ℝ :=
  Real.sqrt (normSq p.κ (lieRate (movingU p) (movingInv p) equatorAngleDirection q))

private def traceNormWeight (κ : ℝ) : M3→L[ℝ]ℝ :=
  (-κ) • (Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap)

private theorem angularLength_analytic (p : ChartParameters) {q : MovingInput}
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q)
    (hp : 0<normSq p.κ (lieRate (movingU p) (movingInv p) equatorAngleDirection q)) :
    AnalyticAt ℝ (angularLength p) q := by
  let J := lieRate (movingU p) (movingInv p) equatorAngleDirection
  have hJ : AnalyticAt ℝ J q := lieRate_analytic h.compact h.inverse equatorAngleDirection
  have h2 : AnalyticAt ℝ (fun u : MovingInput => traceNormWeight p.κ (J u*J u)) q :=
    AnalyticAt.comp (f:=fun u : MovingInput => J u*J u)
      ((traceNormWeight p.κ).analyticAt (J q*J q)) (hJ.mul hJ)
  change AnalyticAt ℝ (fun u => normSq p.κ (J u)) q at h2
  have hpos : 0<normSq p.κ (J q) := hp
  unfold angularLength
  exact AnalyticAt.comp (f:=fun u => normSq p.κ (J u))
    (positive_sqrt_analytic (normSq p.κ (J q)) hpos) h2

private theorem equator_length_exact (p : ChartParameters) (y : ℝ) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y)) :
    angularLength p (equatorPoint y)=p.d := by
  unfold angularLength
  rw [equator_angular_norm p y hκ h.compact,← hκd,Real.sqrt_sq hd.le]

theorem actual_quiet_offset_S (p : ChartParameters) (y : ℝ) (v : FieldOffsets)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y))
    (hM : AnalyticAt ℝ (movingActualMark p) (equatorAngularJet y)) :
    covectorS (movingActualMark p) (equatorAngularJet y) (offsetDirection v)=
      B p.S0 p.d 0*v 3-p.d*quietHeightRate p v := by
  let q := equatorPoint y
  let U := fun t=>quietOffsets q.1 v t
  let W := equatorAngleDirection
  have h0 : U 0=q := by simp [U,quietOffsets,q,equatorPoint]
  have hU : HasDerivAt U (offsetDirection v) 0 := quietOffsets_derivative (equatorPoint y).1 v
  have hJ : HasDerivAt (fun t => (U t,W)) (offsetDirection v,0) 0 :=
    hU.prodMk (hasDerivAt_const 0 W)
  have hj := hM.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hJ
    (by simp [equatorAngularJet,W,h0,q])
  have hLength : angularLength p q=p.d := equator_length_exact p y hκ hd hκd h
  have hpositive : 0<normSq p.κ (lieRate (movingU p) (movingInv p) W q) := by
    apply Real.sqrt_pos.mp
    change 0<angularLength p q
    rw [hLength]
    exact hd
  have hL := (angularLength_analytic p h hpositive).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hU h0.symm
  have hH := quiet_source_height_offset_deriv p y v ha hab
  have hH0 : literalMovingHeight p (U 0)=0 := by rw [h0]; exact equator_literal_moving_height_zero p y ha hab
  have hL0 : angularLength p (U 0)=p.d := h0.symm ▸ hLength
  have hr : HasDerivAt (fun t => B p.S0 p.d 0+t*v 3) (v 3) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v 3)).const_add (B p.S0 p.d 0))
  have hprod := hH.fun_mul hL
  change HasDerivAt (fun t => literalMovingHeight p (U t)*angularLength p (U t)) _ 0 at hprod
  have hH0' : literalMovingHeight p (quietOffsets (equatorPoint y).1 v 0)=0 := hH0
  simp only [Function.comp_apply,hH0',hL0,zero_mul,add_zero] at hprod
  have hall := ((hr.fun_pow 2).div_const 2 |>.sub_const ((B p.S0 p.d 0)^2/2)).fun_sub hprod
  have he : (fun t => movingActualMark p (U t,W))=
      fun t => (B p.S0 p.d 0+t*v 3)^2/2-(B p.S0 p.d 0)^2/2-
        literalMovingHeight p (U t)*angularLength p (U t) := by
    funext t
    unfold movingActualMark actualJetMark
    dsimp only
    rw [actual_azimuth_derivative]
    simp [U,W,q,quietOffsets,equatorPoint,equatorAngleDirection,cy,cx,movingRadius,angularLength]
  erw [←he] at hall
  have hEq := hj.unique hall
  change covectorS (movingActualMark p) (equatorAngularJet y) (offsetDirection v)=_ at hEq
  rw [hEq]
  norm_num
  ring

theorem actual_quiet_offset_Q (p : ChartParameters) (y : ℝ) (v : FieldOffsets)
    (ha : p.a≠0) (hab : p.a^2+p.b^2=1) (hκ : 0<p.κ) (hd : 0<p.d)
    (hκd : p.d^2=3*p.κ/2)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) (equatorPoint y))
    (hM : ∀ a, AnalyticAt ℝ (movingActualMark p) (equatorAngularJet a)) :
    covectorQ (movingActualMark p) equatorAngularJet y (offsetDirection v)=
      B p.S0 p.d 0*v 3-p.d*quietHeightRate p v := by
  have hz : AnalyticAt ℝ equatorAngularJet y := by
    have hq : AnalyticAt ℝ equatorPoint y :=
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).prod
        analyticAt_const
    exact hq.prod analyticAt_const
  have hP := differential_angular_covector (movingActualMark p) equatorAngularJet y (hM y) hz
  let e : (MovingInput→L[ℝ]ℝ)→L[ℝ]ℝ :=
    ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (offsetDirection v)
  have hD := e.hasFDerivAt.comp_hasDerivAt y hP.hasDerivAt
  have hc : (fun a => covectorP (movingActualMark p) (equatorAngularJet a) (offsetDirection v))=
      fun _ => (B p.S0 p.d 0)^2/2*(v 4) := funext fun a => actual_quiet_offset_P p a v ha hab (hM a)
  change HasDerivAt (fun a => covectorP (movingActualMark p) (equatorAngularJet a) (offsetDirection v))
    (deriv (fun a => covectorP (movingActualMark p) (equatorAngularJet a)) y (offsetDirection v)) y at hD
  rw [hc] at hD
  have h0 := hD.unique (hasDerivAt_const y ((B p.S0 p.d 0)^2/2*(v 4)))
  unfold covectorQ
  change covectorS (movingActualMark p) (equatorAngularJet y) (offsetDirection v)-
    deriv (fun a => covectorP (movingActualMark p) (equatorAngularJet a)) y (offsetDirection v)=_
  rw [h0,sub_zero,actual_quiet_offset_S p y v ha hab hκ hd hκd h (hM y)]

#print axioms quiet_source_height_offset_deriv
#print axioms actual_quiet_offset_S
#print axioms actual_quiet_offset_Q

end
end SAQG.Sections.Gravity.MaterialGramConnection

