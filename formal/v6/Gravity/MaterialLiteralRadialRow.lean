import Gravity.MaterialQuietActualAngular
import Gravity.MaterialMeridianSecond
import Gravity.MaterialQuietMarkRows

/-! The actual lowered spatial column of a pure radial-width variation
of the optical plane. No independent spatial row is assigned. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1250000

private def cxL : MovingInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets))

private def radialOffsetL : MovingInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 3).comp
    (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets)

private def azimuthL : MovingInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ×ℝ)).comp
        (ContinuousLinearMap.fst ℝ Spacetime FieldOffsets)))+
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13=>ℝ) 4).comp
    (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets))

private def opticalProjection (p : ChartParameters) (y : ℝ) (q : MovingInput) : ℝ :=
  Real.cos y*movingLaboratory p q 3+Real.sin y*movingLaboratory p q 4

private theorem optical_projection_exact (p : ChartParameters) (y : ℝ) :
    opticalProjection p y=fun q => movingRadius p q * Real.cos (movingAzimuth q-y) := by
  funext q
  change Real.cos y*(movingRadius p q*Real.cos (movingAzimuth q))+
    Real.sin y*(movingRadius p q*Real.sin (movingAzimuth q))=_
  rw [Real.cos_sub]
  ring

private theorem optical_projection_first (p : ChartParameters) (y : ℝ) (q : MovingInput)
    (t z x w : ℝ) (hB : 0<S p.S0 (cx q)^2-p.d^2) :
    fderiv ℝ (opticalProjection p y) q (nativeQuietDirection t z x w)=
      (B₁ p.S0 p.d (cx q)*x)*Real.cos (movingAzimuth q-y)-
        movingRadius p q*Real.sin (movingAzimuth q-y)*w := by
  have hcx : HasFDerivAt cx cxL q := cxL.hasFDerivAt
  have hR : HasFDerivAt (movingRadius p)
      (B₁ p.S0 p.d (cx q) • cxL+radialOffsetL) q :=
    (((B_hasDeriv p.S0 p.d (cx q) hB).comp_hasFDerivAt q hcx).fun_add radialOffsetL.hasFDerivAt)
  have ha : HasFDerivAt movingAzimuth azimuthL q := azimuthL.hasFDerivAt
  have hd := (hR.fun_mul (ha.sub_const y).cos).fderiv
  rw [optical_projection_exact,hd]
  let v := nativeQuietDirection t z x w
  change movingRadius p q*((-Real.sin (movingAzimuth q-y))*(azimuthL v))+
    Real.cos (movingAzimuth q-y)*(B₁ p.S0 p.d (cx q)*(cxL v)+radialOffsetL v)=_
  have hvx : cxL v=x := rfl
  have hvr : radialOffsetL v=0 := rfl
  have hva : azimuthL v=w := by simp [azimuthL,v,nativeQuietDirection]
  rw [hvx,hvr,hva]
  ring

theorem actual_radial_meridian_projection_hessian
    (p : Reference) (η R t z x a et ez ex ea : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η)) (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let u := nativeQuietDirection t z x a
    let v := nativeQuietDirection et ez ex ea
    let F := movingLaboratory c
    let U := movingU c
    let I := movingInv c
    Real.cos p.y*(secondForm F U I u v q).1 3+
      Real.sin p.y*(secondForm F U I u v q).1 4 =
      (-(1/(2*B p.S0 p.d 0))*x)*ex - B p.S0 p.d 0*a*ea := by
  dsimp only
  let c := physicalQuietParams p η
  let q : MovingInput := (materialRingPoint p.y,0)
  let u := nativeQuietDirection t z x a
  let v := nativeQuietDirection et ez ex ea
  let L := straight q u
  let F := movingLaboratory c
  let U := movingU c
  let I := movingInv c
  let O := opticalProjection c p.y
  have hL : L 0=q := by simp [L,straight]
  have hLine (s : ℝ) : L s=((s*t,s*x,s*z,p.y+s*a),0) := quiet_native_straight_at_ring p.y t z x a s
  have hB0 : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
  have ht : ∀ᶠ s : ℝ in 𝓝 0, s*x∈Ioo (-R) R := by
    have h := (quiet_native_affine_rate 0 x).continuousAt.tendsto
    simp only [zero_add,zero_mul] at h
    exact h.eventually (isOpen_Ioo.mem_nhds hB0)
  have hLineFirst : (fun s => fderiv ℝ O (L s) v)=ᶠ[𝓝 0]
      fun s => (B₁ p.S0 p.d (s*x)*ex)*Real.cos (s*a)-
        B p.S0 p.d (s*x)*Real.sin (s*a)*ea := by
    filter_upwards [ht] with s hs
    have hP : 0<S c.S0 (cx (L s)) ^ 2-c.d^2 := by
      simpa [c,physicalQuietParams,hLine s,cx] using hT (s*x) hs
    have hd := optical_projection_first c p.y (L s) et ez ex ea hP
    simpa [O,v,c,physicalQuietParams,hLine s,cx,cy,movingAzimuth,movingRadius,add_sub_cancel_left] using hd
  have hx : HasDerivAt (fun s : ℝ => s*x) x 0 := by simpa using quiet_native_affine_rate 0 x
  have ha : HasDerivAt (fun s : ℝ => s*a) a 0 := by simpa using quiet_native_affine_rate 0 a
  obtain ⟨hB1,_,_⟩ := actual_meridian_first_rates_second_derivatives p.S0 p.d hp.dpos.ne' hp.radius
  have hB1s := hB1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have hBs := (B_hasDeriv p.S0 p.d 0 (hT 0 hB0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx (by simp)
  have hD := ((hB1s.mul_const ex).fun_mul ha.cos).fun_sub ((hBs.fun_mul ha.sin).mul_const ea)
  have hD0 : deriv (fun s => fderiv ℝ O (L s) v) 0=
      (-(1/(2*B p.S0 p.d 0))*x)*ex - B p.S0 p.d 0*a*ea := by
    rw [hLineFirst.deriv_eq]
    refine hD.deriv.trans ?_
    simp [Function.comp_apply,B₁,S₁]
    try ring
  have hV := targetVelocity_analytic hF.lab hF.compact hF.inverse v
  have h3 := (hV.1 3).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q u) hL.symm
  have h4 := (hV.1 4).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q u) hL.symm
  have hder := ((h3.const_mul (Real.cos p.y)).fun_add (h4.const_mul (Real.sin p.y))).deriv
  have he0 : (fun s => fderiv ℝ O (L s) v)=ᶠ[𝓝 0] fun s =>
      Real.cos p.y*(targetVelocity F U I v (L s)).1 3+
      Real.sin p.y*(targetVelocity F U I v (L s)).1 4 := by
    have hnear := (quiet_native_straight_deriv q u).continuousAt.tendsto
    rw [show straight q u 0=q from hL] at hnear
    filter_upwards [hnear.eventually ((hF.lab 3).eventually_analyticAt.and (hF.lab 4).eventually_analyticAt)] with s hS
    have Hd := (((hS.1.differentiableAt.hasFDerivAt.const_mul (Real.cos p.y))).fun_add
      (hS.2.differentiableAt.hasFDerivAt.const_mul (Real.sin p.y))).fderiv
    change fderiv ℝ O (L s) v=_
    rw [show fderiv ℝ O (L s)=_ from Hd]
    rfl
  have hder' : deriv (fun s => Real.cos p.y*(targetVelocity F U I v (L s)).1 3+
      Real.sin p.y*(targetVelocity F U I v (L s)).1 4) 0=
      Real.cos p.y*(secondForm F U I u v q).1 3+Real.sin p.y*(secondForm F U I u v q).1 4 := hder
  rw [he0.deriv_eq,hder'] at hD0
  exact hD0

#print axioms actual_radial_meridian_projection_hessian
end
end SAQG.Sections.Gravity.MaterialGramConnection

