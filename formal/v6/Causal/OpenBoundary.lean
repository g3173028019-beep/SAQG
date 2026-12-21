import Causal.FullWedge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! §8.4 (2015–2058); §12.1–12.4 (3415–3661).
The actual fixed-shell open boundary has six shell triangles and two
copies of the nine shell edges coned to the tip. Differentiating at fixed
endpoint frames does not mean deleting the open-turn value. -/
namespace SAQG.Causal
open scoped BigOperators Topology
open Filter
noncomputable section

inductive ShellEdge
  | equatorial (missing : Fin 3)
  | north (equator : Fin 3)
  | south (equator : Fin 3)
  deriving DecidableEq, Fintype

def equatorialVertex (i : Fin 3) : Link :=
  if i=0 then .E₁ else if i=1 then .E₂ else .E₃

def ShellEdge.vertices : ShellEdge → Finset Link
  | .equatorial i => if i=0 then {.E₂,.E₃} else if i=1 then {.E₁,.E₃} else {.E₁,.E₂}
  | .north i => {equatorialVertex i,.U}
  | .south i => {equatorialVertex i,.V}

inductive TentHinge
  | pole (i : Link)
  | old (e : ShellEdge)
  | new (e : ShellEdge)
  | side (cap : Bool) (missing : Fin 3)
  deriving DecidableEq

def TentHinge.vertices : TentHinge → Finset TentVertex
  | .pole i => {.old,.new,.shell i}
  | .old e => insert .old (e.vertices.image TentVertex.shell)
  | .new e => insert .new (e.vertices.image TentVertex.shell)
  | .side cap i => (shellFace cap i).image TentVertex.shell

def hingeCells (h : TentHinge) : Finset (Bool × Fin 3) :=
  Finset.univ.filter (fun s => h.vertices ⊆ tentSimplex s.1 s.2)

theorem open_shell_triangle_one_cell (c : Bool) (i : Fin 3) :
    (hingeCells (.side c i)).card = 1 := by
  revert c i
  decide

theorem old_open_hinge_two_cells (e : ShellEdge) :
    (hingeCells (.old e)).card = 2 := by
  cases e <;> rename_i i <;> revert i <;> decide

theorem new_open_hinge_two_cells (e : ShellEdge) :
    (hingeCells (.new e)).card = 2 := by
  cases e <;> rename_i i <;> revert i <;> decide

/-- The old cut triangle attached to a north/equator shell edge never
includes the opposite polar vertex; the top tip is merely an incident ray. -/
theorem north_old_hinge_explicit :
    hingeCells (.old (.north 0)) = {(true,1),(true,2)} := by decide

def triangleDiscriminant (u v w : ℝ) : ℝ :=
  2*u*v + 2*u*w + 2*v*w - u^2 - v^2 - w^2

def hingeArea (u v w : ℝ) : ℝ := Real.sqrt (triangleDiscriminant u v w)/4

def squareLengthPath (a da t : ℝ) : ℝ := a + t*da

def coneArea (u v w du dv t : ℝ) : ℝ :=
  hingeArea (squareLengthPath u du t) (squareLengthPath v dv t) w

def coneNumerator (u v w du dv : ℝ) : ℝ := (v+w-u)*du + (u+w-v)*dv

def coneAreaSlope (u v w du dv t : ℝ) : ℝ :=
  coneNumerator (squareLengthPath u du t) (squareLengthPath v dv t) w du dv /
    (16*coneArea u v w du dv t)

def coneAreaCurvature (u v w du dv t : ℝ) : ℝ :=
  -(du-dv)^2/(16*coneArea u v w du dv t) -
    (coneNumerator (squareLengthPath u du t) (squareLengthPath v dv t) w du dv)^2/
      (256*(coneArea u v w du dv t)^3)

private theorem squareLengthPath_deriv (a da t : ℝ) :
    HasDerivAt (squareLengthPath a da) da t := by
  change HasDerivAt (fun q : ℝ => a+q*da) da t
  simpa using ((hasDerivAt_id t).mul_const da).const_add a

theorem triangle_discriminant_deriv (u v w du dv t : ℝ) :
    HasDerivAt (fun s => triangleDiscriminant (squareLengthPath u du s) (squareLengthPath v dv s) w)
      (2*coneNumerator (squareLengthPath u du t) (squareLengthPath v dv t) w du dv) t := by
  have X := squareLengthPath_deriv u du t
  have Y := squareLengthPath_deriv v dv t
  have h := (((((X.mul Y).const_mul 2).add ((X.const_mul 2).mul_const w)).add
    ((Y.const_mul 2).mul_const w)).sub (X.pow 2)).sub (Y.pow 2) |>.sub_const (w^2)
  convert h using 1
  · funext q
    simp only [triangleDiscriminant, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · simp only [coneNumerator]
    ring

theorem cone_area_derivative (u v w du dv t : ℝ)
    (h : 0 < triangleDiscriminant (squareLengthPath u du t) (squareLengthPath v dv t) w) :
    HasDerivAt (coneArea u v w du dv) (coneAreaSlope u v w du dv t) t := by
  have s := ((triangle_discriminant_deriv u v w du dv t).sqrt h.ne').div_const 4
  have d := (Real.sqrt_pos.2 h).ne'
  convert s using 1
  · rfl
  · unfold coneAreaSlope coneArea hingeArea
    field_simp [d]
    norm_num

private theorem cone_numerator_deriv (u v w du dv t : ℝ) :
    HasDerivAt (fun q => coneNumerator (squareLengthPath u du q) (squareLengthPath v dv q) w du dv)
      (-(du-dv)^2) t := by
  have X := squareLengthPath_deriv u du t
  have Y := squareLengthPath_deriv v dv t
  have h := (((Y.add_const w).sub X).mul_const du).add (((X.add_const w).sub Y).mul_const dv)
  convert h using 1
  · rfl
  · ring

theorem cone_area_slope_derivative (u v w du dv t : ℝ)
    (h : 0 < triangleDiscriminant (squareLengthPath u du t) (squareLengthPath v dv t) w) :
    HasDerivAt (coneAreaSlope u v w du dv) (coneAreaCurvature u v w du dv t) t := by
  have hA : 0<coneArea u v w du dv t := by
    unfold coneArea hingeArea
    exact div_pos (Real.sqrt_pos.2 h) (by norm_num)
  have hd := (cone_numerator_deriv u v w du dv t).div
    ((cone_area_derivative u v w du dv t h).const_mul 16) (mul_ne_zero (by norm_num) hA.ne')
  convert hd using 1
  · rfl
  · unfold coneAreaCurvature coneAreaSlope
    field_simp [hA.ne']
    ring

theorem cone_area_curvature_strict (u v w du dv t : ℝ) (wpos : 0<w)
    (h : 0 < triangleDiscriminant (squareLengthPath u du t) (squareLengthPath v dv t) w)
    (dir : du≠0 ∨ dv≠0) :
    coneAreaCurvature u v w du dv t < 0 := by
  have hA : 0<coneArea u v w du dv t := by
    unfold coneArea hingeArea
    exact div_pos (Real.sqrt_pos.2 h) (by norm_num)
  have dn : 0<16*coneArea u v w du dv t := by positivity
  have sn : 0<256*(coneArea u v w du dv t)^3 := by positivity
  unfold coneAreaCurvature
  by_cases hd : du=dv
  · subst dv
    have he : coneNumerator (squareLengthPath u du t) (squareLengthPath v du t) w du du =
        2*w*du := by unfold coneNumerator; ring
    rw [he]
    have hn : du ≠ 0 := dir.elim id id
    have hp := div_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) wpos.ne') hn)) sn
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, zero_sub]
    exact neg_neg_of_pos hp
  · have ha := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))) dn
    have hb := div_nonneg (sq_nonneg (coneNumerator (squareLengthPath u du t)
      (squareLengthPath v dv t) w du dv)) sn.le
    linarith

/-- An additive fixed normal-frame rapidity shift at an actual open cone hinge
contributes the area Hessian, including when its angular derivative is zero. -/
theorem fixed_anchor_shift_second_variation (c k u v w du dv t : ℝ)
    (h : 0 < triangleDiscriminant (squareLengthPath u du t) (squareLengthPath v dv t) w) :
    HasDerivAt (fun s => c*k*coneAreaSlope u v w du dv s)
      (c*k*coneAreaCurvature u v w du dv t) t :=
  (cone_area_slope_derivative u v w du dv t h).const_mul (c*k)


/-- Actual background area of the old tip–north pole–first equator
hinge along an arbitrary independent eleven-length direction. -/
def DevelopedWedge.oldNorthArea (W : DevelopedWedge) (δ : WedgeDelta) : ℝ → ℝ :=
  coneArea ((W.projLength .U)^2+(W.xColumn .U)^2)
    ((W.projLength .E₁)^2+(W.xColumn .E₁)^2)
    (W.shellSq .U .E₁) (δ.old .U) (δ.old .E₁)

theorem DevelopedWedge.oldNorthArea_eq_mOld (W : DevelopedWedge) (δ : WedgeDelta) (t : ℝ) :
    W.oldNorthArea δ t = hingeArea
      (δ.mOld W.xColumn W.projLength t .U)
      (δ.mOld W.xColumn W.projLength t .E₁) (W.shellSq .U .E₁) := rfl

def DevelopedWedge.oldNorthPoleShift : WedgeDelta :=
  ⟨0, unitLink .U, 0⟩

/-- Fix the frame offset k and charge coefficient c. Even a fixed constant
difference from the original endpoint choice changes the old U-U Hessian;
the pole-variable derivatives do not see this boundary phase. -/
theorem DevelopedWedge.oldNorth_anchor_nonzero (W : DevelopedWedge) {c k : ℝ}
    (hc : c≠0) (hk : k≠0) (ww : 0<W.shellSq .U .E₁)
    (margin : 0 < triangleDiscriminant ((W.projLength .U)^2+(W.xColumn .U)^2)
      ((W.projLength .E₁)^2+(W.xColumn .E₁)^2) (W.shellSq .U .E₁)) :
    deriv (fun t => deriv (fun s => c*k*W.oldNorthArea DevelopedWedge.oldNorthPoleShift s) t) 0 ≠ 0 := by
  let u := (W.projLength .U)^2+(W.xColumn .U)^2
  let v := (W.projLength .E₁)^2+(W.xColumn .E₁)^2
  let w := W.shellSq .U .E₁
  have pt : 0<triangleDiscriminant (squareLengthPath u 1 0) (squareLengthPath v 0 0) w := by
    simpa [squareLengthPath,u,v,w] using margin
  have ev : ∀ᶠ t in nhds (0:ℝ),
    0 < triangleDiscriminant (squareLengthPath u 1 t) (squareLengthPath v 0 t) w := by
    have cont := (triangle_discriminant_deriv u v w 1 0 0).continuousAt
    exact cont.eventually (eventually_gt_nhds pt)
  have eq : (fun t => deriv (fun s => c*k*W.oldNorthArea DevelopedWedge.oldNorthPoleShift s) t)
      =ᶠ[nhds (0:ℝ)] (fun t => c*k*coneAreaSlope u v w 1 0 t) := by
    filter_upwards [ev] with t ht
    have hd := (cone_area_derivative u v w 1 0 t ht).const_mul (c*k)
    simpa [oldNorthPoleShift, oldNorthArea, unitLink, u, v, w] using hd.deriv
  have hsecond := (fixed_anchor_shift_second_variation c k u v w 1 0 0 pt).congr_of_eventuallyEq eq
  rw [hsecond.deriv]
  exact mul_ne_zero (mul_ne_zero hc hk)
    (ne_of_lt (cone_area_curvature_strict u v w 1 0 0 ww pt (Or.inl one_ne_zero)))


/-- Future unit normal and the two correctly normalized adapted null rays
in the developed oriented (-,+) normal plane, TeX 1800–1807, 1947–53. -/
def unitNormal (b : ℝ) : ℝ × ℝ := (Real.cosh b, Real.sinh b)
def nullPlus (a : ℝ) : ℝ × ℝ := (Real.exp a/√2, Real.exp a/√2)
def nullMinus (a : ℝ) : ℝ × ℝ := (Real.exp (-a)/√2, -(Real.exp (-a)/√2))
def anchoredRapidity (a b : ℝ) : ℝ :=
  (1/2)*Real.log ((-lorentzDot (unitNormal b) (nullMinus a))/
    (-lorentzDot (unitNormal b) (nullPlus a)))

theorem anchored_rapidity_formula (a b : ℝ) : anchoredRapidity a b = b-a := by
  have hs : (√(2:ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hplus : -lorentzDot (unitNormal b) (nullPlus a) =
      (Real.cosh b-Real.sinh b)*(Real.exp a/√2) := by simp only [lorentzDot,unitNormal,nullPlus]; ring
  have hminus : -lorentzDot (unitNormal b) (nullMinus a) =
      (Real.cosh b+Real.sinh b)*(Real.exp (-a)/√2) := by simp only [lorentzDot,unitNormal,nullMinus]; ring
  unfold anchoredRapidity
  rw [hplus,hminus,Real.cosh_add_sinh,Real.cosh_sub_sinh,
    ← mul_div_assoc,← mul_div_assoc,← Real.exp_add,← Real.exp_add,
    div_div_div_cancel_right₀ hs,← Real.exp_sub, Real.log_exp]
  ring

theorem fixed_adapted_frame_offset (a b k : ℝ) :
    anchoredRapidity (a+k) b - anchoredRapidity a b = -k := by
  simp only [anchored_rapidity_formula]
  ring

theorem unshifted_common_frame_cancels (a b c : ℝ) :
    anchoredRapidity a b + anchoredRapidity b c = anchoredRapidity a c := by
  simp only [anchored_rapidity_formula]
  ring

theorem fixed_adapted_frame_offset_derivative (a b : ℝ → ℝ) (t k : ℝ) :
    HasDerivAt (fun s => anchoredRapidity (a s+k) (b s) -
      anchoredRapidity (a s) (b s)) 0 t := by
  simpa only [fixed_adapted_frame_offset] using (hasDerivAt_const t (-k))

section AnchoredPath
variable {H C F : Type} [Fintype H] [Fintype C] [Fintype F]

/-- Signed conormals vanish off actual incidence. Their contraction supplies
the angular speed, as at TeX 2042–2051. The exterior reference contributes
one fixed signed rapidity correction per hinge (zero on the interior).
The conormal equation is the area closure of each developed tetrahedron,
not an assertion about the action or its Hessian. -/
structure FixedAnchorPath (H C F : Type) [Fintype H] [Fintype F] where
  area : H → ℝ → ℝ
  areaD : H → ℝ → ℝ
  areaDD : H → ℝ → ℝ
  angle : C → H → ℝ → ℝ
  anchor : H → ℝ
  signedConormal : C → F → Fin 3 → H → ℝ → ℝ
  normalSpeed : C → F → Fin 3 → ℝ → ℝ
  area_deriv : ∀ h t, HasDerivAt (area h) (areaD h t) t
  areaD_deriv : ∀ h t, HasDerivAt (areaD h) (areaDD h t) t
  angle_deriv : ∀ c h t, HasDerivAt (angle c h)
    (∑ f : F, ∑ i : Fin 3, signedConormal c f i h t*normalSpeed c f i t) t
  area_closure : ∀ c f i t, (∑ h : H, area h t * signedConormal c f i h t)=0

variable (A : FixedAnchorPath H C F)

def FixedAnchorPath.turn (h : H) (t : ℝ) : ℝ := A.anchor h + ∑ c : C, A.angle c h t
def FixedAnchorPath.turnD (h : H) (t : ℝ) : ℝ :=
  ∑ c : C, ∑ f : F, ∑ i : Fin 3, A.signedConormal c f i h t*A.normalSpeed c f i t
def FixedAnchorPath.action (charge t : ℝ) : ℝ :=
  charge * ∑ h : H, A.area h t * A.turn h t

theorem FixedAnchorPath.turn_deriv (h : H) (t : ℝ) :
    HasDerivAt (A.turn h) (A.turnD h t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun (c : C) _ => A.angle_deriv c h t)
  exact hd.const_add (A.anchor h)

/-- Finite Lorentzian Schläfli cancellation for a fixed adapted
anchor, with all internal and open-boundary turns included. -/
theorem FixedAnchorPath.weighted_angle_zero (t : ℝ) :
    (∑ h : H, A.area h t * A.turnD h t) = 0 := by
  unfold turnD
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [← mul_assoc, ← Finset.sum_mul, A.area_closure, zero_mul]

theorem FixedAnchorPath.action_variation (charge t : ℝ) :
    HasDerivAt (A.action charge) (charge * ∑ h : H, A.areaD h t * A.turn h t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun (h : H) _ =>
    (A.area_deriv h t).mul (A.turn_deriv h t))
  have hs := hd.const_mul charge
  unfold action
  simpa only [Pi.mul_apply, Finset.sum_add_distrib, A.weighted_angle_zero, add_zero] using hs

/-- The exact twice differentiated finite fixed-anchor action. At developed
flatness the term with areaDD disappears only on closed interior hinges,
not on every open boundary hinge. This is a directional Hessian, with no
assumption of the target exterior Hessian or endpoint phases. -/
theorem FixedAnchorPath.action_second_variation (charge t : ℝ) :
    HasDerivAt (deriv (A.action charge))
      (charge * ∑ h : H, (A.areaDD h t * A.turn h t + A.areaD h t * A.turnD h t)) t := by
  have eq : deriv (A.action charge) = fun s => charge * ∑ h : H, A.areaD h s * A.turn h s := by
    funext s
    exact (A.action_variation charge s).deriv
  rw [eq]
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun (h : H) _ =>
    (A.areaD_deriv h t).mul (A.turn_deriv h t))).const_mul charge

/-- Relative anchor effect on Hessians is exactly area curvature weighted by
the anchor differences. The integrated angular derivative is unchanged. -/
theorem FixedAnchorPath.shifted_anchor_hessian (charge : ℝ) (shift : H → ℝ) (t : ℝ) :
    let B : FixedAnchorPath H C F := { A with anchor := fun h => A.anchor h + shift h }
    deriv (deriv (B.action charge)) t - deriv (deriv (A.action charge)) t =
      charge * ∑ h : H, A.areaDD h t * shift h := by
  dsimp only
  have hb := (FixedAnchorPath.action_second_variation
    {A with anchor := fun h => A.anchor h+shift h} charge t).deriv
  rw [hb, (A.action_second_variation charge t).deriv]
  simp only [turn, turnD, add_right_comm (A.anchor _) (shift _) _, mul_add,
    Finset.sum_add_distrib]
  ring

end AnchoredPath

#print axioms old_open_hinge_two_cells
#print axioms cone_area_curvature_strict
#print axioms DevelopedWedge.oldNorth_anchor_nonzero
#print axioms FixedAnchorPath.action_second_variation
#print axioms FixedAnchorPath.shifted_anchor_hessian

end
end SAQG.Causal

