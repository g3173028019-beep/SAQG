import Causal.Section12NativeFiniteTilt
import Causal.ActualFlatCutWardTangent
/-! All four independent cut displacements, same physical Q, arbitrary
and different lateral offsets at every cut. The registered shell moves
by one actual common ambient normal, with frozen shell lengths to first order. -/
namespace SAQG.Causal.FacetTransport
noncomputable section
set_option maxHeartbeats 580000
local notation "M" => middleMetricLinear
def lateralCut (p z : ℝ) : FlatWardVector := p•heightTangent+z•northAxis
def shearBack (p z : ℝ) (u : DisplacementCovector ℝ) : DisplacementCovector ℝ :=
  ⟨u.t-z*u.polar/p,u.e₁,u.e₂,u.polar⟩
def tiltedWardVel (p z : ℝ) (u : TipDirections) :=
  flatWardLiftCovector (shearBack p z (cutTipCovector u))
def tiltedWardTip (p z : ℝ) (u : TipDirections) (t : ℝ) := lateralCut p z+t•tiltedWardVel p z u

theorem tilted_flat_tip_lift (p z : ℝ) (hp : p≠0) (u : TipDirections) :
    M (lateralCut p z) (tiltedWardVel p z u)=p*(cutTipCovector u).t ∧
    flatWardAmbientRead (tiltedWardVel p z u)=shearBack p z (cutTipCovector u) := by
  have H := actual_flat_ward_every_tip_covector (shearBack p z (cutTipCovector u))
  have t := congrArg DisplacementCovector.t H
  have v := congrArg DisplacementCovector.polar H
  change M heightTangent (tiltedWardVel p z u)=(cutTipCovector u).t-z*(cutTipCovector u).polar/p at t
  change M northAxis (tiltedWardVel p z u)=(cutTipCovector u).polar at v
  refine ⟨?_,H⟩
  unfold lateralCut
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,t,v]
  field_simp [hp];ring

private theorem quadratic (v w r s : FlatWardVector) :
    HasDerivAt (fun t : ℝ=>flatWardSquaredEdge (v+t•r) (w+t•s)) (2*M (v-w) (r-s)) 0 := by
  let a:=M (v-w) (v-w);let b:=2*M (v-w) (r-s);let c:=M (r-s) (r-s)
  have f (t : ℝ) : flatWardSquaredEdge (v+t•r) (w+t•s)=a+t*b+t^2*c := by
    unfold flatWardSquaredEdge;rw [show (v+t•r)-(w+t•s)=(v-w)+t•(r-s) by rw [smul_sub];abel]
    change M ((v-w)+t•(r-s)) ((v-w)+t•(r-s))=_
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [middle_metric_symm (r-s) (v-w)];dsimp [a,b,c];ring
  simp_rw [f]
  convert (((hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).mul_const b)).add
    (((hasDerivAt_id (0:ℝ)).pow 2).mul_const c)) using 1 <;> simp [b] <;> rfl

private theorem zero_shell (p z q : ℝ) (i : Link) :
    2*M (lateralCut p z-actualShellVector i) (flatWardShellVelocity q i)=
      -(if i=Link.U then p*q else 0) := by
  have S : M northAxis flatWardNormal=0 := actual_flat_ward_normal_shell .U
  have V : M (actualShellVector i) flatWardNormal=0 := actual_flat_ward_normal_shell i
  have T : M heightTangent flatWardNormal=-(1:ℝ)/2 := actual_flat_ward_normal_height
  by_cases N : i=Link.U
  · simp only [flatWardShellVelocity,N,if_true,lateralCut,map_sub,map_add,map_smul,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,S,T,actual_flat_ward_normal_shell]
    have SU : M (actualShellVector .U) flatWardNormal=0 := actual_flat_ward_normal_shell .U
    rw [SU];ring
  · simp [flatWardShellVelocity,N]

theorem native_tilted_gauge_leg (p z q : ℝ) (hp : p≠0) (u : TipDirections) (i : Link) :
    HasDerivAt (fun t=>flatWardSquaredEdge (tiltedWardTip p z u t) (flatWardShell q t i))
      (tipDifferential p (cutTipCovector u) i+if i=Link.U then p*q else 0) 0 := by
  let v:=tiltedWardVel p z u;let w:=flatWardShellVelocity q i
  have A := tilted_flat_tip_lift p z hp u
  let v₀ := flatWardLiftCovector (cutTipCovector u)
  have E := actual_flat_ward_every_tip_covector (cutTipCovector u)
  have U (j : Link) : M (actualShellVector j) v=M (actualShellVector j) v₀ := by
    have a := congrArg DisplacementCovector.e₁ A.2;have b := congrArg DisplacementCovector.e₂ A.2
    have c := congrArg DisplacementCovector.polar A.2
    have d := congrArg DisplacementCovector.e₁ E;have e := congrArg DisplacementCovector.e₂ E
    have f := congrArg DisplacementCovector.polar E
    change M (actualShellVector .E₁) v=_ at a
    change M (actualShellVector .E₂) v=_ at b
    change M (actualShellVector .U) v=_ at c
    change M (actualShellVector .E₁) v₀=_ at d
    change M (actualShellVector .E₂) v₀=_ at e
    change M (actualShellVector .U) v₀=_ at f
    have r : actualShellVector .E₃= -(actualShellVector .E₁+actualShellVector .E₂) := by ext <;> norm_num [actualShellVector,obliqueReferencePoint]
    have s : actualShellVector .V= -actualShellVector .U := by ext <;> norm_num [actualShellVector,obliqueReferencePoint]
    cases j
    · exact a.trans d.symm
    · exact b.trans e.symm
    · simp only [r,map_neg,LinearMap.neg_apply,map_add,LinearMap.add_apply,a,b,d,e];rfl
    · exact c.trans f.symm
    · simp only [s,map_neg,LinearMap.neg_apply,c,f];rfl
  have M₀ := actual_flat_ward_leg_jet p 0 u i
  have S : flatWardShell 0=fun _ i=>actualShellVector i := by funext t j;simp [flatWardShell,flatWardShellVelocity]
  rw [S] at M₀
  have D := quadratic (p•heightTangent) (actualShellVector i) v₀ 0
  simp only [smul_zero,add_zero,sub_zero] at D
  change HasDerivAt (fun t=>flatWardSquaredEdge (p•heightTangent+t•v₀) (actualShellVector i)) _ 0 at M₀
  have G := D.unique M₀
  simp only [mul_zero,ite_self,add_zero] at G
  have T := congrArg DisplacementCovector.t E
  change M heightTangent v₀=(cutTipCovector u).t at T
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,T] at G
  have Q := quadratic (lateralCut p z) (actualShellVector i) v w
  apply Q.congr_deriv
  rw [map_sub,mul_sub,zero_shell p z q i,sub_neg_eq_add]
  rw [map_sub,LinearMap.sub_apply,A.1,U,G]

theorem native_tilted_constant_Q (p z q : ℝ) (hp : p≠0) (u : TipDirections) :
    physicalQ p (fun i=>deriv (fun t=>flatWardSquaredEdge (tiltedWardTip p z u t) (flatWardShell q t i)) 0)=q := by
  simp_rw [(native_tilted_gauge_leg p z q hp u _).deriv]
  have e := actual_flat_ward_same_Q p q hp u
  simp_rw [(actual_flat_ward_leg_jet p q u _).deriv] at e
  exact e

#print axioms tilted_flat_tip_lift
#print axioms native_tilted_gauge_leg
#print axioms native_tilted_constant_Q
end
end SAQG.Causal.FacetTransport
