import Gravity.MaterialLiteralPhaseMetric
import Gravity.MaterialLiteralDeltaFRow

/-! Exact null spatial column of the genuine registered phase offset:
the literal normal–tangent readouts and normal metric variations both
vanish, so the actual covariant spatial row pairings vanish. -/
open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialRankClosure
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1550000

theorem literal_phase_equator_is_quiet (p : ChartParameters) (y : ℝ) :
    quietPhasePoint p (quietRingFShiftJet y)=(materialRingPoint y,0) := by
  apply Prod.ext
  · rfl
  · change literalPhaseOffsets 0=0
    funext i
    fin_cases i <;> simp [quietPhasePoint,literalPhaseOffsets,quietRingFShiftJet,materialRingPoint]

theorem literal_phase_native_dir (p : ChartParameters) (t z x y : ℝ) :
    quietPhasePoint p (fShiftNativeDir t z x y)=nativeQuietDirection t z x y := by
  apply Prod.ext
  · rfl
  · change literalPhaseOffsets 0=0
    funext i
    fin_cases i <;> simp [quietPhasePoint,literalPhaseOffsets,fShiftNativeDir,nativeQuietDirection]

theorem actual_phase_lowered_spatial_reading_zero
    (p : Reference) (η R t z x y et ez ex ey : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧
      0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let n := quietPhasePoint c fShiftHeightDirection
    let u := nativeQuietDirection t z x y
    let v := nativeQuietDirection et ez ex ey
    (-2:ℝ)*targetPair p.κ (targetVelocity (movingLaboratory c) (movingU c) (movingInv c) n q)
      (secondForm (movingLaboratory c) (movingU c) (movingInv c) u v q)=
      0 := by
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
  let N := quietPhasePoint c n
  let U := quietPhasePoint c u
  let V := quietPhasePoint c v
  have hQ : quietPhasePoint c q=Q := literal_phase_equator_is_quiet c p.y
  have hQ0 : literalFShiftPoint c (latitudeZero q)=Q :=
    literal_f_shift_equator_is_quiet c p.y
  have hnear (a : FShiftJet) :
      ∀ᶠ s : ℝ in 𝓝 0, AnalyticFieldAt f F C (quietPhasePoint c (fShiftLine q a s)) := by
    have H := (quiet_native_straight_deriv Q (quietPhasePoint c a)).continuousAt.tendsto
    rw [show straight Q (quietPhasePoint c a) 0=Q from by simp [straight]] at H
    simpa only [phase_line_is_affine,hQ] using H.eventually hF.eventually
  have hnear0 (a : FShiftJet) :
      ∀ᶠ s : ℝ in 𝓝 0, AnalyticFieldAt f F C (literalFShiftPoint c (latitudeZero (fShiftLine q a s))) := by
    have H := (quiet_native_straight_deriv Q (literalFShiftPoint c (latitudeZero a))).continuousAt.tendsto
    rw [show straight Q (literalFShiftPoint c (latitudeZero a)) 0=Q from by simp [straight]] at H
    have he (s : ℝ) : latitudeZero (fShiftLine q a s)=fShiftLine (latitudeZero q) (latitudeZero a) s := by
      simp [latitudeZero,fShiftLine]
    simpa only [he,literal_f_shift_line_is_affine,hQ0] using H.eventually hF.eventually
  have hnearX (a : FShiftJet) : ∀ᶠ s : ℝ in 𝓝 0, (fShiftLine q a s).x∈Ioo (-R) R := by
    have H := (quiet_native_affine_rate 0 a.x).continuousAt.tendsto
    simp only [zero_add,zero_mul] at H
    have hx : (0:ℝ)∈Ioo (-R) R := ⟨by linarith,hR⟩
    simpa [fShiftLine,q,quietRingFShiftJet] using H.eventually (isOpen_Ioo.mem_nhds hx)
  have hCross (a b : FShiftJet) (hb : b.h=0) :
      (fun s => G N (quietPhasePoint c b) (straight Q (quietPhasePoint c a) s))=ᶠ[𝓝 0] fun _=>0 := by
    filter_upwards [hnear a,hnear0 a,hnearX a] with s hFx hF0 hX
    rw [←hQ,←phase_line_is_affine]
    have H := actual_phase_gram_pair c (fShiftLine q a s) n b R hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.mix hp.compact_axial hp.compact_radius hR hX hT hFx hF0
    simpa [G,inducedGram,f,F,C,N,phaseMeasuredVelocity,hb,n,fShiftHeightDirection,c,physicalQuietParams] using H
  have hN (a b : FShiftJet) (hb : b.h=0) :
      scalarPartial (G N (quietPhasePoint c b)) (quietPhasePoint c a) Q=0 := by
    have ht : scalarPartial (G N (quietPhasePoint c b)) (quietPhasePoint c a) Q=
        deriv (fun s => G N (quietPhasePoint c b) (straight Q (quietPhasePoint c a) s)) 0 :=
      source_gram_partial_along_line c Q N (quietPhasePoint c b) (quietPhasePoint c a) hF
    rw [ht,(hCross a b hb).deriv_eq]
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv
  let g₀ := -u.t*v.t+u.z*v.z+u.x*v.x+(S p.S0 0)^2*u.y*v.y
  have hC : (fun s => G U V (straight Q N s))=ᶠ[𝓝 0] fun _ => g₀ := by
    filter_upwards [hnear n,hnear0 n,hnearX n] with s hFx hF0 hX
    rw [←hQ,←phase_line_is_affine]
    have H := actual_phase_gram_pair c (fShiftLine q n s) u v R hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.mix hp.compact_axial hp.compact_radius hR hX hT hFx hF0
    simpa [G,inducedGram,f,F,C,U,V,phaseMeasuredVelocity,u,v,n,fShiftLine,q,quietRingFShiftJet,fShiftHeightDirection,
      fShiftNativeDir,c,physicalQuietParams,g₀] using H
  have hC' : scalarPartial (G U V) N Q=0 := by
    have ht : scalarPartial (G U V) N Q=deriv (fun s => G U V (straight Q N s)) 0 :=
      source_gram_partial_along_line c Q U V N hF
    rw [ht,hC.deriv_eq]
    exact (hasDerivAt_const 0 g₀).deriv
  have hRows := initial_spatial_Gram_rows p.κ hF N U V
  change 2*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C U V Q)=
    scalarPartial (G N V) U Q+scalarPartial (G N U) V Q-scalarPartial (G U V) N Q at hRows
  rw [hN u v rfl,hN v u rfl,hC'] at hRows
  change (-2:ℝ)*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C _ _ Q)=_
  rw [←literal_phase_native_dir c t z x y,←literal_phase_native_dir c et ez ex ey]
  change (-2:ℝ)*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C U V Q)=_
  simpa using congrArg Neg.neg hRows

#print axioms actual_phase_lowered_spatial_reading_zero
end
end SAQG.Sections.Gravity.MaterialGramConnection

