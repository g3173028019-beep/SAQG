import Gravity.MaterialLiteralFShiftMetric
import Gravity.MaterialMeridianSecond

/-! The true ambient measured spatial response to the paper's
delta-f normal: the only nonzero row at the ring is xx. -/
open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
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
set_option maxHeartbeats 1450000

def quietRingFShiftJet (y : ℝ) : FShiftJet := ⟨0,0,0,y,0⟩
def fShiftNativeDir (t z x y : ℝ) : FShiftJet := ⟨t,x,z,y,0⟩

theorem literal_f_shift_equator_is_quiet (p : ChartParameters) (y : ℝ) :
    literalFShiftPoint p (quietRingFShiftJet y)=(materialRingPoint y,0) := by
  apply Prod.ext
  · rfl
  · change literalFShiftOffsets p 0=0
    funext i
    fin_cases i <;> simp [literalFShiftOffsets]

theorem literal_f_shift_native_dir (p : ChartParameters) (t z x y : ℝ) :
    literalFShiftPoint p (fShiftNativeDir t z x y)=nativeQuietDirection t z x y := by
  apply Prod.ext
  · rfl
  · change literalFShiftOffsets p 0=0
    funext i
    fin_cases i <;> simp [literalFShiftOffsets]

theorem source_gram_partial_along_line (p : ChartParameters) (q u v a : MovingInput)
    (h : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) q) :
    scalarPartial (inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) u v) a q=
      deriv (fun s => inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p) u v (straight q a s)) 0 := by
  have H := targetPair_analytic p.κ (targetVelocity_analytic h.lab h.compact h.inverse u)
    (targetVelocity_analytic h.lab h.compact h.inverse v)
  exact (H.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q a) (by simp [straight])).deriv.symm

theorem actual_delta_f_lowered_spatial_reading
    (p : Reference) (η R t z x y et ez ex ey : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧
      0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let n := literalFShiftPoint c fShiftHeightDirection
    let u := nativeQuietDirection t z x y
    let v := nativeQuietDirection et ez ex ey
    (-2:ℝ)*targetPair p.κ (targetVelocity (movingLaboratory c) (movingU c) (movingInv c) n q)
      (secondForm (movingLaboratory c) (movingU c) (movingInv c) u v q)=x*ex/p.d := by
  dsimp only
  let c := physicalQuietParams p η
  let q := quietRingFShiftJet p.y
  let Q : MovingInput := (materialRingPoint p.y,0)
  let n := fShiftHeightDirection
  let u := fShiftNativeDir t z x y
  let v := fShiftNativeDir et ez ex ey
  let f := movingLaboratory c
  let F := movingU c
  let C := movingInv c
  let G := inducedGram p.κ f F C
  let N := literalFShiftPoint c n
  let U := literalFShiftPoint c u
  let V := literalFShiftPoint c v
  have hQ : literalFShiftPoint c q=Q := literal_f_shift_equator_is_quiet c p.y
  have hnear (a : FShiftJet) :
      ∀ᶠ s : ℝ in 𝓝 0, AnalyticFieldAt f F C (literalFShiftPoint c (fShiftLine q a s)) := by
    have H := (quiet_native_straight_deriv Q (literalFShiftPoint c a)).continuousAt.tendsto
    rw [show straight Q (literalFShiftPoint c a) 0=Q from by simp [straight]] at H
    have hw := H.eventually hF.eventually
    simpa only [literal_f_shift_line_is_affine,hQ] using hw
  have hnearX (a : FShiftJet) : ∀ᶠ s : ℝ in 𝓝 0, (fShiftLine q a s).x∈Ioo (-R) R := by
    have H := (quiet_native_affine_rate 0 a.x).continuousAt.tendsto
    simp only [zero_add,zero_mul] at H
    have hx : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
    simpa [fShiftLine,q,quietRingFShiftJet] using H.eventually (isOpen_Ioo.mem_nhds hx)
  have hCross (a b : FShiftJet) (hb : b.h=0) :
      (fun s => G N (literalFShiftPoint c b) (straight Q (literalFShiftPoint c a) s))=ᶠ[𝓝 0]
        fun s => f₁ p.S0 p.d (s*a.x)*b.x := by
    filter_upwards [hnear a,hnearX a] with s hFx hX
    rw [←hQ,←literal_f_shift_line_is_affine]
    have H := actual_f_shift_cross_normal_metric c (fShiftLine q a s) b R hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.mix hp.compact_axial hp.compact_radius hR hX hT hFx
    simpa [G,inducedGram,f,F,C,N,n,fShiftMeasuredVelocity,fShiftLine,q,quietRingFShiftJet,hb,c,physicalQuietParams] using H
  have hN (a b : FShiftJet) (hb : b.h=0) :
      scalarPartial (G N (literalFShiftPoint c b)) (literalFShiftPoint c a) Q=
        ((-1/(2*p.d))*a.x)*b.x := by
    have ⟨_,hD,_⟩ := actual_meridian_first_rates_second_derivatives p.S0 p.d hp.dpos.ne' hp.radius
    have hLine : HasDerivAt (fun s : ℝ => s*a.x) a.x 0 := by
      simpa using quiet_native_affine_rate 0 a.x
    have hD' := ((hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)).mul_const b.x).deriv
    have hp' : scalarPartial (G N (literalFShiftPoint c b)) (literalFShiftPoint c a) Q=
        deriv (fun s => G N (literalFShiftPoint c b) (straight Q (literalFShiftPoint c a) s)) 0 :=
      source_gram_partial_along_line c Q N (literalFShiftPoint c b) (literalFShiftPoint c a) hF
    rw [hp',(hCross a b hb).deriv_eq]
    simpa [Function.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,mul_comm,mul_assoc,mul_left_comm] using hD'
  have hConst : (fun s => G U V (straight Q N s))=ᶠ[𝓝 0] fun _ =>
      -u.t*v.t+u.z*v.z+u.x*v.x+(S p.S0 0)^2*u.y*v.y := by
    filter_upwards [hnear n,hnearX n] with s hFx hX
    rw [←hQ,←literal_f_shift_line_is_affine]
    have H := actual_f_shift_metric_pair c (fShiftLine q n s) u v R hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.mix hp.compact_axial hp.compact_radius hR hX hT hFx
    simpa [G,inducedGram,f,F,C,U,V,u,v,n,fShiftMeasuredVelocity,fShiftLine,q,quietRingFShiftJet,fShiftHeightDirection,
      fShiftNativeDir,c,physicalQuietParams] using H
  have hConst' : scalarPartial (G U V) N Q=0 := by
    have hp' : scalarPartial (G U V) N Q=deriv (fun s => G U V (straight Q N s)) 0 :=
      source_gram_partial_along_line c Q U V N hF
    rw [hp',hConst.deriv_eq]
    exact (hasDerivAt_const (0:ℝ) _).deriv
  have hRows := initial_spatial_Gram_rows p.κ hF N U V
  change 2*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C U V Q)=
    scalarPartial (G N V) U Q+scalarPartial (G N U) V Q-scalarPartial (G U V) N Q at hRows
  rw [hN u v rfl,hN v u rfl,hConst'] at hRows
  change (-2:ℝ)*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C _ _ Q)=_
  rw [←literal_f_shift_native_dir c t z x y,←literal_f_shift_native_dir c et ez ex ey]
  change (-2:ℝ)*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C U V Q)=_
  calc
    _ = -(((-1/(2*p.d))*u.x)*v.x+((-1/(2*p.d))*v.x)*u.x-0) := by linear_combination -hRows
    _ = x*ex/p.d := by
      dsimp only [u,v,fShiftNativeDir]
      ring

#print axioms actual_delta_f_lowered_spatial_reading
end
end SAQG.Sections.Gravity.MaterialGramConnection

