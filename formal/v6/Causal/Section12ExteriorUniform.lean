import Causal.Section12NativeFiniteTilt
/-! A whole open neighborhood of the collapsed cut p=2: normalize only
the vanishing pole ray, before taking the geometric continuity margin.
The unnormalized gap remains strictly positive at every positive width. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 620000
abbrev TiltArgs := (ℝ×ℝ)×(ℝ×ℝ)
def tOrigin : TiltArgs := ((2,2),(0,0))
def tRef (old : Bool) : TiltArgs := if old then ((2,3),(0,0)) else ((1,2),(0,0))
def tipPts (q : TiltArgs) :=
  lateralPoint q.1.1 q.1.2 (q.2.1+q.2.2*q.1.1) (q.2.1+q.2.2*q.1.2)
def tReg (q : TiltArgs) := lateralLineRegistration q.1.1 q.1.2 q.2.1 q.2.2

def extVec (q : TiltArgs) (i : RegisteredOpenHinge) (r : TentVertex) :=
  tipPts q r-tipPts q i.base

def extT (q : TiltArgs) (i : RegisteredOpenHinge) :=
  middleTangentGram (extVec q i (.shell i.edge.first)) (extVec q i (.shell i.edge.second))
def extNorm (q : TiltArgs) (i : RegisteredOpenHinge) (r : FlatWardVector) :=
  middleProjectedGram (extVec q i (.shell i.edge.first)) (extVec q i (.shell i.edge.second)) r r

private theorem latAp (q : TiltArgs) (i : RegisteredOpenHinge) (r s : TentVertex) :
    apexGram (referenceVaried (tReg q)) i.base r s=middleMetricLinear (extVec q i r) (extVec q i s) := by
  unfold apexGram tReg lateralLineRegistration
  simp only [actual_lateral_length_read]
  let P := tipPts q
  change (middleMetricLinear (P i.base-P r) (P i.base-P r)+middleMetricLinear (P i.base-P s) (P i.base-P s)-
    middleMetricLinear (P r-P s) (P r-P s))/2=middleMetricLinear (P r-P i.base) (P s-P i.base)
  simp only [map_sub,LinearMap.sub_apply]
  rw [middle_metric_symm (P r) (P i.base),middle_metric_symm (P s) (P i.base),middle_metric_symm (P s) (P r)];ring

theorem latExt_tangent (q : TiltArgs) (i : RegisteredOpenHinge) :
    registeredExteriorTangentDet (tReg q) i=extT q i := by
  change hingeGramDet (apexGram (referenceVaried (tReg q)) i.base) (.shell i.edge.first) (.shell i.edge.second)=_
  unfold hingeGramDet extT middleTangentGram
  simp only [latAp]

theorem latExt_norm (q : TiltArgs) (i : RegisteredOpenHinge) (r : TentVertex) :
    registeredExteriorGram (tReg q) i r r=extNorm q i (extVec q i r) := by
  change coneProjection (apexGram (referenceVaried (tReg q)) i.base) (.shell i.edge.first) (.shell i.edge.second) r r=_
  unfold coneProjection hingeGramDet extNorm
  rw [middle_projected_gram_formula]
  unfold middleTangentGram
  simp only [latAp]

def normalizedRay₀ (q : TiltArgs) (i : RegisteredOpenHinge) : FlatWardVector :=
  match i with
  | .old _ => lineVel q.2.2
  | .new _ => -lineVel q.2.2
  | .side _ _ => extVec q i .old
def scale₀ (q : TiltArgs) (i : RegisteredOpenHinge) : ℝ :=
  match i with | .old _ | .new _ => q.1.2-q.1.1 | .side _ _ => 1

theorem ext_actual_ray₀ (q : TiltArgs) (i : RegisteredOpenHinge) :
    extVec q i i.ray0=scale₀ q i•normalizedRay₀ q i := by
  cases i with
  | old e => ext <;> simp [scale₀,normalizedRay₀,extVec,tipPts,lateralPoint,
       RegisteredOpenHinge.base,RegisteredOpenHinge.ray0,lineVel] <;> ring
  | new e => ext <;> simp [scale₀,normalizedRay₀,extVec,tipPts,lateralPoint,
       RegisteredOpenHinge.base,RegisteredOpenHinge.ray0,lineVel] <;> ring
  | side b k => simp [scale₀,normalizedRay₀,RegisteredOpenHinge.ray0]

def ext₀ (q : TiltArgs) (i : RegisteredOpenHinge) := extNorm q i (normalizedRay₀ q i)
def ext₁ (q : TiltArgs) (i : RegisteredOpenHinge) (s : Bool×Fin 3) := extNorm q i (extVec q i (i.ray1 s))

theorem actual_ext_scaled_first (q : TiltArgs) (i : RegisteredOpenHinge) :
    registeredExteriorGram (tReg q) i i.ray0 i.ray0=(scale₀ q i)^2*ext₀ q i := by
  rw [latExt_norm,ext_actual_ray₀]
  unfold ext₀ extNorm
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul];ring

private theorem base_old (q : TiltArgs) (i : RegisteredOpenHinge) (r : Link) : extVec q i (.shell r)=actualShellVector r-tipPts q i.base := rfl

private theorem old_cmp (e : ShellEdge) :
    extT tOrigin (.old e)=extT (tRef true) (.old e) ∧
      ext₀ tOrigin (.old e)=ext₀ (tRef true) (.old e) ∧
      ∀ s, ext₁ tOrigin (.old e) s=ext₁ (tRef true) (.old e) s :=
  ⟨rfl,rfl,fun _=>rfl⟩
private theorem new_cmp (e : ShellEdge) :
    extT tOrigin (.new e)=extT (tRef false) (.new e) ∧
      ext₀ tOrigin (.new e)=ext₀ (tRef false) (.new e) ∧
      ∀ s, ext₁ tOrigin (.new e) s=ext₁ (tRef false) (.new e) s :=
  ⟨rfl,rfl,fun _=>rfl⟩
private theorem side_cmp (b : Bool) (k : Fin 3) :
    let i := RegisteredOpenHinge.side b k
    extT tOrigin i=extT (tRef true) i ∧ ext₀ tOrigin i=ext₀ (tRef true) i ∧
      ∀ s, ext₁ tOrigin i s=ext₁ (tRef false) i s :=
  ⟨rfl,rfl,fun _=>rfl⟩

private theorem refMargins (w : Bool) (i : RegisteredOpenHinge) (s : Bool×Fin 3) (S : s∈hingeCells i.hinge) :
    0<extT (tRef w) i ∧ 0<ext₀ (tRef w) i ∧ 0<ext₁ (tRef w) i s := by
  let q := tRef w
  have W : q.1.1<q.1.2 := by cases w <;> norm_num [q,tRef]
  have X : 1≤q.1.1 := by cases w <;> norm_num [q,tRef]
  have Y : q.1.2≤3 := by cases w <;> norm_num [q,tRef]
  have E : tReg q=heightRegistration q.1.1 q.1.2 := by
    cases w <;> simp [q,tReg,tRef,lateralLineRegistration,lateral_registration_at_axis]
  have C : ExteriorBranchAt (tReg q) := E ▸ actual_all_height_exterior_branch X W Y
  have E₀ : scale₀ q i=1 := by cases i <;> cases w <;> norm_num [q,tRef,scale₀]
  obtain ⟨T,F⟩:=C i
  obtain ⟨N,J,_⟩:=F s S
  rw [latExt_tangent] at T
  change 0<registeredExteriorGram (tReg q) i i.ray0 i.ray0 at N
  rw [actual_ext_scaled_first,E₀,one_pow,one_mul] at N
  change 0<registeredExteriorGram (tReg q) i (i.ray1 s) (i.ray1 s) at J
  rw [latExt_norm] at J
  exact ⟨T,N,J⟩

theorem exterior_regularized_margins (i : RegisteredOpenHinge) (s : Bool×Fin 3) (S : s∈hingeCells i.hinge) :
    0<extT tOrigin i ∧ 0<ext₀ tOrigin i ∧ 0<ext₁ tOrigin i s := by
  have p := refMargins true i s S; have m := refMargins false i s S
  cases i with
  | old e => simpa only [(old_cmp e).1,(old_cmp e).2.1,(old_cmp e).2.2] using p
  | new e => simpa only [(new_cmp e).1,(new_cmp e).2.1,(new_cmp e).2.2] using m
  | side b k =>
    rw [(side_cmp b k).1,(side_cmp b k).2.1,(side_cmp b k).2.2];exact ⟨p.1,p.2.1,m.2.2⟩

#print axioms latExt_tangent
#print axioms latExt_norm
#print axioms ext_actual_ray₀
#print axioms actual_ext_scaled_first
#print axioms exterior_regularized_margins
end
end SAQG.Causal.FacetTransport
