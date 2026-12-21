import CK.QuietSheetMark
import Gravity.QuietActualField
import Gravity.MaterialLiteralBlockFirstJet
import Gravity.MaterialQuietActualAngular
/-! Pointwise static-product metric of the actual zero-offset native
quiet chart, for an arbitrary real spacetime direction and point. -/
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.QuietAnalyticChart
open SAQG.Sections.Gravity.QuietMaterialReference
open SAQG.Sections.Gravity.MaterialMarkRemainder SAQG.Sections.Gravity.MaterialSecondJets
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

private theorem quiet_norm_rotation (p : ChartParameters) (q : Spacetime) (dU : M3) :
    normSq p.κ (movingInv p (q,0)*dU)=
      normSq p.κ (referenceRotatedLeft p.κ p.k (cy (q,0))
        (centralSource p (q,0)) (axialSource p (q,0)) p.θ 0 dU) := by
  let y := cy (q,0)
  let Z₀ := centralSource p (q,0)
  let z₀ := axialSource p (q,0)
  let G₀ := G (p.k*z₀+0) p.θ (p.k*z₀-0)
  let Cg := GInv (p.k*z₀+0) p.θ (p.k*z₀-0)
  have hc : Cg*G₀=1 := mul_eq_one_comm.mp (G_inverse _ _ _)
  have hgi : G₀*Cg=1 := G_inverse _ _ _
  have hR : offOffset (q,0)=0 := by simp [offOffset]
  have hL : movingInv p (q,0)=Cg*E (T0 p.κ) (-Z₀)*P0Inverse y := by
    unfold movingInv movingCompactInv
    rw [hR]
    simp [E,G₀,Cg,Z₀,z₀,y,Matrix.mul_assoc]
  have hrot : G₀*(movingInv p (q,0)*dU)*Cg=referenceRotatedLeft p.κ p.k y Z₀ z₀ p.θ 0 dU := by
    rw [hL]
    unfold referenceRotatedLeft
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc G₀ Cg,hgi,Matrix.one_mul]
  have h := pair_conjugation p.κ G₀ Cg (movingInv p (q,0)*dU) (movingInv p (q,0)*dU) hc
  rw [hrot] at h
  exact h.symm

theorem actual_quiet_sheet_native_static_metric (p : ChartParameters) (t x z y R : ℝ)
    (v : QuietMaterialReference.Tangent)
    (hκ : 0<p.κ) (hd : p.d≠0) (ha : p.a≠0) (haC : p.a^2=p.κ*p.k^2*(1+Real.cos p.θ))
    (hdC : p.d^2=3*p.κ/2) (hab : p.a^2+p.b^2=1)
    (hR : 0<R) (hx : x∈Ioo (-R) R) (hTube : ∀ u∈Ioo (-R) R,0<S p.S0 u^2-p.d^2)
    (hRad : 0≤1-(B₁ p.S0 p.d x)^2-(f₁ p.S0 p.d x)^2)
    (hF : AnalyticFieldAt (movingLaboratory p) (movingU p) (movingInv p) ((t,x,z,y),0)) :
    inducedGram p.κ (movingLaboratory p) (movingU p) (movingInv p)
      (nativeQuietDirection v.t v.z v.x v.y) (nativeQuietDirection v.t v.z v.x v.y) ((t,x,z,y),0) =
      -v.t^2+v.z^2+v.x^2+(S p.S0 x)^2*v.y^2 := by
  let q : MovingInput:=((t,x,z,y),0)
  let d:=nativeQuietDirection v.t v.z v.x v.y
  let X:=fun u : ℝ=> x+u*v.x
  let Zs:=fun u : ℝ=> z+u*v.z
  let Ts:=fun u : ℝ=> t+u*v.t
  let Ys:=fun u : ℝ=> y+u*v.y
  let Bt:=fun u=>B p.S0 p.d (X u)
  let Ft:=fun u=>f p.S0 p.d (X u)
  let Zt:=fun u=>Z p.S0 p.d (X u)
  let Ft₁:=fun u=>(Ft u+Zt u)/Real.sqrt 2
  let Zt₁:=fun u=>(Zt u-Ft u)/Real.sqrt 2
  let L₀:=fun u=>p.b*Zs u-p.a*Ft₁ u
  let Λ:=fun u=>Real.sinh p.η*Ts u+Real.cosh p.η*L₀ u
  let T₀:=fun u=>Real.cosh p.η*Ts u+Real.sinh p.η*L₀ u
  let Zb:=fun u=>Zs u+p.b*Ft₁ u/p.a
  let BP:=B₁ p.S0 p.d x*v.x
  let FP:=f₁ p.S0 p.d x*v.x
  let ZP:=Z₁ p.S0 p.d x*v.x
  let FD:=(FP+ZP)/Real.sqrt 2
  let ZD:=(ZP-FP)/Real.sqrt 2
  let LD:=p.b*v.z-p.a*FD
  let ΛD:=Real.sinh p.η*v.t+Real.cosh p.η*LD
  let TD:=Real.cosh p.η*v.t+Real.sinh p.η*LD
  let BD:=v.z+p.b*FD/p.a
  have xD : HasDerivAt X v.x 0 := by simpa [X,mul_comm] using quiet_native_affine_rate x v.x
  have yD : HasDerivAt Ys v.y 0 := by simpa [Ys,mul_comm] using quiet_native_affine_rate y v.y
  have zD : HasDerivAt Zs v.z 0 := by simpa [Zs,mul_comm] using quiet_native_affine_rate z v.z
  have tD : HasDerivAt Ts v.t 0 := by simpa [Ts,mul_comm] using quiet_native_affine_rate t v.t
  have bD : HasDerivAt Bt BP 0 := by
    simpa [Bt,BP,mul_comm,Function.comp_def] using (B_hasDeriv p.S0 p.d x (hTube x hx)).comp_of_eq 0 xD (by simp [X])
  have fD : HasDerivAt Ft FP 0 := by
    simpa [Ft,FP,mul_comm,Function.comp_def] using (f_hasDeriv p.S0 p.d x (hTube x hx) hd).comp_of_eq 0 xD (by simp [X])
  have ZD₀ : HasDerivAt Zt ZP 0 := by
    simpa [Zt,ZP,mul_comm,Function.comp_def] using (Z_hasDeriv p.S0 p.d R x hx hR hTube).comp_of_eq 0 xD (by simp [X])
  have fD₁ : HasDerivAt Ft₁ FD 0 := (fD.fun_add ZD₀).div_const _
  have zD₁ : HasDerivAt Zt₁ ZD 0 := (ZD₀.fun_sub fD).div_const _
  have Ld : HasDerivAt L₀ LD 0 := (zD.const_mul _).fun_sub (fD₁.const_mul _)
  have Λd : HasDerivAt Λ ΛD 0 := (tD.const_mul _).fun_add (Ld.const_mul _)
  have Td : HasDerivAt T₀ TD 0 := (tD.const_mul _).fun_add (Ld.const_mul _)
  have Zd : HasDerivAt Zb BD 0 := zD.fun_add ((fD₁.const_mul _).div_const _)
  have St (a : ℝ) : straight q d a=((Ts a,X a,Zs a,Ys a),0) :=
    literal_quiet_straight t x z y v.t v.z v.x v.y a
  have LabE (i : Fin 5) : (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) d q).1 i =
      deriv (fun u=>movingLaboratory p (straight q d u) i) 0 := by
    have h := (hF.lab i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (quiet_native_straight_deriv q d) (by simp [straight,q])
    exact h.deriv.symm
  have LabPath (i : Fin 5) : (fun u=>movingLaboratory p (straight q d u) i)=
      fun u=> ![T₀ u,Real.cos (Λ u),2+Real.sin (Λ u),Bt u*Real.cos (Ys u),Bt u*Real.sin (Ys u)] i := by
    funext u
    rw [St]
    fin_cases i <;>
      simp [movingLaboratory,movingActualField,tSource,arcSource,cx,cy,ct,cz,T₀,Λ,L₀,Ft₁,Ft,Zt,Bt]
  have Lab (i : Fin 5) : (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) d q).1 i =
      ![TD,-Real.sin (Λ 0)*ΛD,Real.cos (Λ 0)*ΛD,
        BP*Real.cos y-B p.S0 p.d x*Real.sin y*v.y,BP*Real.sin y+B p.S0 p.d x*Real.cos y*v.y] i := by
    rw [LabE,LabPath]
    fin_cases i
    · exact Td.deriv
    · simpa [Function.comp_def,smul_eq_mul,mul_comm] using ((Real.hasDerivAt_cos (Λ 0)).scomp 0 Λd).deriv
    · simpa [Function.comp_def,smul_eq_mul,mul_comm] using (((Real.hasDerivAt_sin (Λ 0)).scomp 0 Λd).const_add 2).deriv
    · simpa [Bt,X,Ys,sub_eq_add_neg,mul_comm,mul_left_comm,mul_assoc] using
        (bD.fun_mul ((Real.hasDerivAt_cos (Ys 0)).scomp 0 yD)).deriv
    · simpa [Bt,X,Ys,mul_comm,mul_left_comm,mul_assoc] using
        (bD.fun_mul ((Real.hasDerivAt_sin (Ys 0)).scomp 0 yD)).deriv
  have KPath : (fun a=>movingU p (straight q d a))=
      fun a=>referenceCompact p.κ p.k (Ys a) (Zt₁ a) (Zb a) p.θ 0 := by
    funext a;rw [St]
    unfold movingU
    rw [zero_offsets_actual_compact]
    simp [Zt₁,Zb,cx,cy,cz,centralSource,axialSource,Ft₁,Ft,Zt]
  have Kd := hF.compact.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (quiet_native_straight_deriv q d) (by simp [straight,q])
  have K := exact_nonlinear_block_first_jet_metric p.κ p.k hκ Ys Zt₁ Zb (fun _=>p.θ) v.y ZD BD 0 yD zD₁ Zd (hasDerivAt_const 0 _)
  dsimp only at K
  have CC : normSq p.κ (lieRate (movingU p) (movingInv p) d q)=
      (3*p.κ/2)*v.y^2+ZD^2+p.κ*p.k^2*(1+Real.cos p.θ)*BD^2 := by
    change normSq p.κ (movingInv p q*fderiv ℝ (movingU p) q d)=_
    have kd : opVelocity (fun a=>movingU p (straight q d a)) 0=fderiv ℝ (movingU p) q d:=Kd.deriv
    rw [KPath] at kd
    rw [←kd,quiet_norm_rotation]
    have EY : cy q=Ys 0 := by simp [cy,q,Ys]
    have EZ : centralSource p q=Zt₁ 0 := by simp [centralSource,q,cx,Zt₁,Zt,Ft,X]
    have EB : axialSource p q=Zb 0 := by simp [axialSource,q,cx,cz,Zb,Zs,Ft₁,Ft,Zt,X]
    rw [EY,EZ,EB]
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using K
  have Cref := quiet_metric_with_compact_current p.κ p.k p.θ p.S0 p.d p.a p.b p.η x y (Λ 0) (Zb 0) v
    hκ ha haC hdC hab (hTube x hx) hRad
  dsimp only [quietComponents] at Cref
  rw [compact_line_element _ _ _ _ _ _ _ _ _ _ _ hκ] at Cref
  change targetPair p.κ (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) d q)
    (targetVelocity (movingLaboratory p) (movingU p) (movingInv p) d q)=_
  unfold targetPair laboratoryPair
  change _+normSq p.κ (lieRate (movingU p) (movingInv p) d q)=_
  simp only [Lab,Matrix.cons_val_zero,Matrix.cons_val_succ,CC]
  dsimp [TD,ΛD,LD,FD,BD,ZD,BP,FP,ZP] at *
  convert Cref using 1 <;> ring

#print axioms actual_quiet_sheet_native_static_metric
end
end SAQG.Sections.Gravity.MaterialGramConnection
