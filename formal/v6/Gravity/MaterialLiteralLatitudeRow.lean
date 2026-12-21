import Gravity.MaterialLiteralLatitudeMetric
import Gravity.MaterialLiteralDeltaFRow

/-! The actual latitude normal's six spatial contractions. Orthogonality
and the nonzero latitude response come from the same literal θ-offset
metric, not from identifying a free normal metric variation by label. -/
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

theorem literal_latitude_equator_is_quiet (p : ChartParameters) (y : ℝ) :
    latitudePoint p (quietRingFShiftJet y)=(materialRingPoint y,0) := by
  apply Prod.ext
  · rfl
  · change literalLatitudeOffsets 0=0
    funext i
    fin_cases i <;> simp [latitudePoint,literalLatitudeOffsets,quietRingFShiftJet,materialRingPoint]

theorem literal_latitude_native_dir (p : ChartParameters) (t z x y : ℝ) :
    latitudePoint p (fShiftNativeDir t z x y)=nativeQuietDirection t z x y := by
  apply Prod.ext
  · rfl
  · change literalLatitudeOffsets 0=0
    funext i
    fin_cases i <;> simp [latitudePoint,literalLatitudeOffsets,fShiftNativeDir,nativeQuietDirection]

private theorem latitude_axis_rate_at_x_zero (p : ChartParameters) (q v : FShiftJet)
    (h : q.x=0) : latitudeAxialRate p q v=v.z+shearRate p.a p.b*v.x := by
  simp [latitudeAxialRate,latitudeZero,fShiftCompactRates,fShiftQuadRates,h,
    (equator_values p.S0 p.d).2.2.1,(equator_values p.S0 p.d).2.2.2,
    shearRate,meridianFsRate]
  ring

theorem actual_latitude_lowered_spatial_reading
    (p : Reference) (η R t z x y et ez ex ey : ℝ)
    (hp : SourceRange p) (hR : 0<R)
    (hT : ∀ u∈Ioo (-R) R, 0<S p.S0 u^2-p.d^2 ∧
      0≤1-(B₁ p.S0 p.d u)^2-(f₁ p.S0 p.d u)^2)
    (hF : AnalyticFieldAt (movingLaboratory (physicalQuietParams p η))
      (movingU (physicalQuietParams p η)) (movingInv (physicalQuietParams p η))
      (materialRingPoint p.y,0)) :
    let c := physicalQuietParams p η
    let q : MovingInput := (materialRingPoint p.y,0)
    let n := latitudePoint c fShiftHeightDirection
    let u := nativeQuietDirection t z x y
    let v := nativeQuietDirection et ez ex ey
    (-2:ℝ)*targetPair p.κ (targetVelocity (movingLaboratory c) (movingU c) (movingInv c) n q)
      (secondForm (movingLaboratory c) (movingU c) (movingInv c) u v q)=
      latScale p.κ p.k p.θ*(z+shearRate p.a p.b*x)*(ez+shearRate p.a p.b*ex) := by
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
  let N := latitudePoint c n
  let U := latitudePoint c u
  let V := latitudePoint c v
  have hQ : latitudePoint c q=Q := literal_latitude_equator_is_quiet c p.y
  have hQ0 : literalFShiftPoint c (latitudeZero q)=Q :=
    literal_f_shift_equator_is_quiet c p.y
  have hnear (a : FShiftJet) :
      ∀ᶠ s : ℝ in 𝓝 0, AnalyticFieldAt f F C (latitudePoint c (fShiftLine q a s)) := by
    have H := (quiet_native_straight_deriv Q (latitudePoint c a)).continuousAt.tendsto
    rw [show straight Q (latitudePoint c a) 0=Q from by simp [straight]] at H
    simpa only [latitude_line_is_affine,hQ] using H.eventually hF.eventually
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
  have hNullRate (q' : FShiftJet) : latitudeAxialRate c q' n=0 := by
    simp [latitudeAxialRate,n,fShiftHeightDirection,fShiftCompactRates,fShiftQuadRates,latitudeZero]
  have hCross (a b : FShiftJet) (hb : b.h=0) :
      (fun s => G N (latitudePoint c b) (straight Q (latitudePoint c a) s))=ᶠ[𝓝 0] fun _=>0 := by
    filter_upwards [hnear a,hnear0 a,hnearX a] with s hFx hF0 hX
    rw [←hQ,←latitude_line_is_affine]
    have H := actual_latitude_gram_pair c (fShiftLine q a s) n b R hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.mix hp.compact_axial hp.compact_radius hR hX hT hFx hF0
    rw [hNullRate (fShiftLine q a s)] at H
    simpa [G,inducedGram,f,F,C,N,latitudeMeasuredVelocity,hb,n,fShiftHeightDirection,c,physicalQuietParams] using H
  have hN (a b : FShiftJet) (hb : b.h=0) :
      scalarPartial (G N (latitudePoint c b)) (latitudePoint c a) Q=0 := by
    have ht : scalarPartial (G N (latitudePoint c b)) (latitudePoint c a) Q=
        deriv (fun s => G N (latitudePoint c b) (straight Q (latitudePoint c a) s)) 0 :=
      source_gram_partial_along_line c Q N (latitudePoint c b) (latitudePoint c a) hF
    rw [ht,(hCross a b hb).deriv_eq]
    exact (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv
  let bz := u.z+shearRate p.a p.b*u.x
  let dz := v.z+shearRate p.a p.b*v.x
  let g₀ := -u.t*v.t+u.z*v.z+u.x*v.x+(S p.S0 0)^2*u.y*v.y
  have hC : (fun s => G U V (straight Q N s))=ᶠ[𝓝 0] fun s =>
      g₀+latitudeAxialChange c s*bz*dz := by
    filter_upwards [hnear n,hnear0 n,hnearX n] with s hFx hF0 hX
    rw [←hQ,←latitude_line_is_affine]
    have H := actual_latitude_gram_pair c (fShiftLine q n s) u v R hp.κpos hp.dpos.ne'
      hp.apos.ne' hp.mix hp.compact_axial hp.compact_radius hR hX hT hFx hF0
    have hx0 : (fShiftLine q n s).x=0 := by simp [fShiftLine,q,n,quietRingFShiftJet,fShiftHeightDirection]
    rw [latitude_axis_rate_at_x_zero c _ u hx0,latitude_axis_rate_at_x_zero c _ v hx0,hx0] at H
    simpa [G,inducedGram,f,F,C,U,V,latitudeMeasuredVelocity,u,v,n,fShiftLine,q,quietRingFShiftJet,fShiftHeightDirection,
      fShiftNativeDir,c,physicalQuietParams,g₀,bz,dz] using H
  have hC' : scalarPartial (G U V) N Q=latScale p.κ p.k p.θ*bz*dz := by
    have ht : scalarPartial (G U V) N Q=deriv (fun s => G U V (straight Q N s)) 0 :=
      source_gram_partial_along_line c Q U V N hF
    rw [ht,hC.deriv_eq]
    have hcos := ((hasDerivAt_id (0:ℝ)).const_add p.θ).cos
    have hexp := (hcos.sub_const (Real.cos p.θ)).const_mul (p.κ*p.k^2)
    have h := (((hexp.mul_const bz).mul_const dz).const_add g₀).deriv
    simpa [latitudeAxialChange,c,physicalQuietParams,latScale,mul_neg] using h
  have hRows := initial_spatial_Gram_rows p.κ hF N U V
  change 2*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C U V Q)=
    scalarPartial (G N V) U Q+scalarPartial (G N U) V Q-scalarPartial (G U V) N Q at hRows
  rw [hN u v rfl,hN v u rfl,hC'] at hRows
  change (-2:ℝ)*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C _ _ Q)=_
  rw [←literal_latitude_native_dir c t z x y,←literal_latitude_native_dir c et ez ex ey]
  change (-2:ℝ)*targetPair p.κ (targetVelocity f F C N Q) (secondForm f F C U V Q)=_
  simpa [bz,dz,u,v,fShiftNativeDir] using congrArg Neg.neg hRows

#print axioms actual_latitude_lowered_spatial_reading
end
end SAQG.Sections.Gravity.MaterialGramConnection

