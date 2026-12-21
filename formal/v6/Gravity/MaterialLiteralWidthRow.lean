import Gravity.MaterialQuietActualAngular

/-! Actual Cartesian arc-normal width coefficient of the quiet source
second form, using its own radius and arc coordinate. -/
open Set Filter
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.QuietAnalyticMeridian
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1100000

private def widthOffsetCLM : MovingInput→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13 => ℝ) 2).comp
    (ContinuousLinearMap.snd ℝ Spacetime FieldOffsets)

def actualArcRadius (q : MovingInput) : ℝ := 1+widthOffsetCLM q
def actualArcCoordinate (p : ChartParameters) (q : MovingInput) : ℝ := arcSource p q+q.2 1

private theorem actualArcRadius_hasFDerivAt (q : MovingInput) :
    HasFDerivAt actualArcRadius widthOffsetCLM q := widthOffsetCLM.hasFDerivAt.const_add 1

private theorem actualArcCoordinate_analytic (p : ChartParameters) (q : MovingInput)
    (hz : AnalyticAt ℝ (Z p.S0 p.d) (cx q)) (hb : AnalyticAt ℝ (B p.S0 p.d) (cx q)) :
    AnalyticAt ℝ (actualArcCoordinate p) q := by
  have ht : AnalyticAt ℝ ct q := analyticAt_fst.comp analyticAt_fst
  have hx : AnalyticAt ℝ cx q := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hZc : AnalyticAt ℝ (Z p.S0 p.d ∘ cx) q := hz.comp hx
  have hF : AnalyticAt ℝ (f p.S0 p.d ∘ cx) q :=
    (((hb.pow 2).sub analyticAt_const).div_const).comp hx
  have hzz : AnalyticAt ℝ cz q := analyticAt_fst.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_fst))
  have ho : AnalyticAt ℝ (fun v : MovingInput => v.2 1) q :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 13 => ℝ) 1).analyticAt _).comp analyticAt_snd
  have hL : AnalyticAt ℝ (fun r => p.b*cz r-p.a*((f p.S0 p.d (cx r)+
      Z p.S0 p.d (cx r))/Real.sqrt 2)) q :=
    ((analyticAt_const (v:=p.b)).mul hzz).sub
      ((analyticAt_const (v:=p.a)).mul ((hF.add hZc).div_const (c:=Real.sqrt 2)))
  change AnalyticAt ℝ (fun r => Real.sinh p.η*ct r+Real.cosh p.η*
      (p.b*cz r-p.a*((f p.S0 p.d (cx r)+Z p.S0 p.d (cx r))/Real.sqrt 2))+r.2 1) q
  exact (((analyticAt_const (v:=Real.sinh p.η)).mul ht).add
    ((analyticAt_const (v:=Real.cosh p.η)).mul hL)).add ho

private theorem actualArcCoordinate_ring_rate
    (p : Reference) (η R dt dz dx dy : ℝ)
    (hp : SourceRange p) (hR : 0<R) (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2)
    (hA : AnalyticAt ℝ (actualArcCoordinate (physicalQuietParams p η)) (materialRingPoint p.y,0)) :
    fderiv ℝ (actualArcCoordinate (physicalQuietParams p η)) (materialRingPoint p.y,0)
      (nativeQuietDirection dt dz dx dy)=Real.sinh η*dt+Real.cosh η*(p.b*dz-p.a*meridianFsRate*dx) := by
  let q : MovingInput := (materialRingPoint p.y,0)
  let u := nativeQuietDirection dt dz dx dy
  have h1 := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q u) (by simp [straight,q])
  obtain ⟨_,hf,hz⟩ := quiet_native_meridian_linear_rates p R dx hp hR hT
  have ht : HasDerivAt (fun s : ℝ => s*dt) dt 0 := by simpa using quiet_native_affine_rate 0 dt
  have hzz : HasDerivAt (fun s : ℝ => s*dz) dz 0 := by simpa using quiet_native_affine_rate 0 dz
  have hF := (hf.fun_add hz).div_const (Real.sqrt 2)
  have h2 := (ht.const_mul (Real.sinh η)).fun_add
    (((hzz.const_mul p.b).fun_sub (hF.const_mul p.a)).const_mul (Real.cosh η))
  have he : (fun s => actualArcCoordinate (physicalQuietParams p η) (straight q u s))=
      fun s : ℝ => Real.sinh η*(s*dt)+Real.cosh η*(p.b*(s*dz)-p.a*((f p.S0 p.d (s*dx)+Z p.S0 p.d (s*dx))/Real.sqrt 2)) := by
    funext s
    rw [quiet_native_straight_at_ring]
    simp [actualArcCoordinate,arcSource,physicalQuietParams,ct,cx,cz]
  change HasDerivAt (fun s => actualArcCoordinate (physicalQuietParams p η) (straight q u s)) _ 0 at h1
  rw [he] at h1
  simpa [meridianFsRate,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h1.unique h2

theorem actual_arc_normal_hessian
    (p : Reference) (η R dt dz dx dy et ez ex ey : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧ 0<1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η)) (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let u := nativeQuietDirection dt dz dx dy
    let v := nativeQuietDirection et ez ex ey
    let du := Real.sinh η*dt+Real.cosh η*(p.b*dz-p.a*meridianFsRate*dx)
    let dv := Real.sinh η*et+Real.cosh η*(p.b*ez-p.a*meridianFsRate*ex)
    (secondForm (movingLaboratory c) (movingU c) (movingInv c) u v q).1 1= -(du*dv) := by
  dsimp only
  let c := physicalQuietParams p η
  let q : MovingInput := (materialRingPoint p.y,0)
  let u := nativeQuietDirection dt dz dx dy
  let v := nativeQuietDirection et ez ex ey
  let L := straight q u
  let A := actualArcCoordinate c
  let W := fun r => movingLaboratory c r 1
  have hAb : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
  have hz := real_meridian_Z_analytic_at p.S0 p.d R 0 hp.dpos.ne' hR hAb hT
  have hb := real_meridian_B_analytic p.S0 p.d 0 (hT 0 hAb).1
  have hA : AnalyticAt ℝ A q := actualArcCoordinate_analytic c q hz hb
  have hA0 : A q=0 := by simp [A,q,c,actualArcCoordinate,arcSource,materialRingPoint,physicalQuietParams,ct,cx,cz,f,Z]
  have hR0 : actualArcRadius q=1 := by simp [actualArcRadius,widthOffsetCLM,q]
  have hRv : widthOffsetCLM v=0 := by simp [widthOffsetCLM,v,nativeQuietDirection]
  have hRu : widthOffsetCLM u=0 := by simp [widthOffsetCLM,u,nativeQuietDirection]
  have hL : L 0=q := by simp [L,straight]
  have hLd := quiet_native_straight_deriv q u
  have hdA := hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLd hL.symm
  have hdR := (actualArcRadius_hasFDerivAt q).comp_hasDerivAt_of_eq 0 hLd hL.symm
  have hpD := hA.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLd hL.symm
  have hdAv := hpD.clm_apply (hasDerivAt_const 0 v)
  have hDeriv := (hdR.fun_mul hdA.sin.neg).fun_mul hdAv
  have hdW := (hF.lab 1).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLd hL.symm
  have hdWv := hdW.clm_apply (hasDerivAt_const 0 v)
  have hh : ∀ᶠ s : ℝ in 𝓝 0, AnalyticAt ℝ A (L s) := by
    have ht := hLd.continuousAt.tendsto
    rw [show straight q u 0=q from hL] at ht
    exact ht.eventually hA.eventually_analyticAt
  have he : (fun s => fderiv ℝ W (L s) v)=ᶠ[𝓝 0]
      (fun s => actualArcRadius (L s)*(-Real.sin (A (L s)))*(fderiv ℝ A (L s) v)) := by
    filter_upwards [hh] with s hs
    have Hd := ((actualArcRadius_hasFDerivAt (L s)).fun_mul hs.differentiableAt.hasFDerivAt.cos).fderiv
    change fderiv ℝ W (L s)=_ at Hd
    rw [Hd]
    change actualArcRadius (L s)*((-Real.sin (A (L s)))*(fderiv ℝ A (L s) v))+
      Real.cos (A (L s))*widthOffsetCLM v=_
    rw [hRv,mul_zero,add_zero]
    ring
  have hm : deriv (fun s => fderiv ℝ W (L s) v) 0=
      -(fderiv ℝ A q u * fderiv ℝ A q v) := by
    rw [he.deriv_eq]
    simpa only [Function.comp_apply,show straight q u 0=q from hL,hA0,hR0,hRu,Pi.neg_apply,
      Real.sin_zero,Real.cos_zero,
      one_mul,zero_mul,mul_zero,add_zero,zero_add,neg_zero,neg_mul]
      using hDeriv.deriv
  have hx : (secondForm (movingLaboratory c) (movingU c) (movingInv c) u v q).1 1=
      deriv (fun s => fderiv ℝ W (L s) v) 0 := by
    have hV := (targetVelocity_analytic hF.lab hF.compact hF.inverse v).1 1
    have H := hV.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLd hL.symm
    exact H.deriv.symm
  rw [hx,hm,actualArcCoordinate_ring_rate p η R dt dz dx dy hp hR (fun x hx => (hT x hx).1) hA,
    actualArcCoordinate_ring_rate p η R et ez ex ey hp hR (fun x hx => (hT x hx).1) hA]

#print axioms actual_arc_normal_hessian
end
end SAQG.Sections.Gravity.MaterialGramConnection

