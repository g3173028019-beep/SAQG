import Gravity.PartitionJump

/-! Actual affine simplex-star geometry for the linearized argument. In four
dimensions choose v=(1,2,4,8) and epsilon=1/1000, in the construction preceding
normal:regge. The common interior hinge joins 0 to (1,1,0,0) to (1,1,1,1).
Its four Kuhn simplices have two independent fixed-pair swaps. -/
namespace SAQG.Sections.Gravity.AffineStar
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Coord := Fin 4 → ℝ
def d4 (u v : Coord) : ℝ := u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3
def tilt : Coord := ![1,2,4,8]
def axis (i : Fin 4) : Coord := fun j => if i=j then 1 else 0

def lorentz (x y : Coord) : ℝ := d4 x y - (1001/85000 : ℝ)*d4 x tilt * d4 y tilt
def dualLorentz (l : Coord) : ℝ := d4 l l - (1001/85 : ℝ)*(d4 l tilt)^2

theorem d4_comm (x y : Coord) : d4 x y=d4 y x := by unfold d4; ring

theorem d4_sq_nonneg (x : Coord) : 0≤d4 x x := by unfold d4; exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- Euclidean Cauchy--Schwarz verified by the six explicit area minors.
This is used with an oblique hyperplane, not an assumed positive-definite
condition for the Lorentz form itself. -/
theorem d4_cauchy (x y : Coord) : (d4 x y)^2≤d4 x x*d4 y y := by
  let s := (x 0*y 1-x 1*y 0)^2+(x 0*y 2-x 2*y 0)^2+(x 0*y 3-x 3*y 0)^2+
         (x 1*y 2-x 2*y 1)^2+(x 1*y 3-x 3*y 1)^2+(x 2*y 3-x 3*y 2)^2
  have hS : 0≤s := by dsimp [s]; positivity
  have heq : d4 x x*d4 y y-(d4 x y)^2=s := by dsimp [d4,s]; ring
  linarith

/-- Restriction to any unit-cube Kuhn facet is spacelike with the *same*
strict coefficient margin. The squared projection of v on its covector
is at least 1 and Euclidean normal norm at most √2. -/
theorem facet_spacelike_with_margin (l x : Coord)
    (pos : 0<d4 l l) (small : d4 l l≤2) (proj : 1≤(d4 tilt l)^2)
    (tangent : d4 l x=0) :
    (831/170000:ℝ)*d4 x x ≤ lorentz x x := by
  let b := d4 tilt l/d4 l l
  let w : Coord := fun i => tilt i-b*l i
  have htilt : d4 tilt tilt=85 := by norm_num [d4,tilt]
  have id1 : d4 w x=d4 tilt x := by
    have h : d4 w x = d4 tilt x - b*d4 l x := by unfold d4 w; ring
    rw [h,tangent,mul_zero,sub_zero]
  have id2 : d4 w w=85-(d4 tilt l)^2/d4 l l := by
    have h : d4 w w=d4 tilt tilt-2*b*d4 tilt l+b^2*d4 l l := by unfold d4 w; ring
    rw [h,htilt]; dsimp [b]
    field_simp
    <;> ring
  have proj' : (1/2 : ℝ)≤(d4 tilt l)^2/d4 l l := (le_div_iff₀ pos).mpr (by linarith)
  have dw : d4 w w ≤ (169/2:ℝ) := by rw [id2]; linarith
  have hc := (d4_cauchy w x).trans (mul_le_mul_of_nonneg_right dw (d4_sq_nonneg x))
  rw [id1,d4_comm tilt x] at hc
  unfold lorentz
  have h := mul_le_mul_of_nonneg_left hc (show (0:ℝ)≤1001/85000 by norm_num)
  nlinarith

/-- Four cells. A coordinate map records the position of each physical axis
in the Kuhn order. It is its own inverse because the two swaps are disjoint. -/
def order (c : Bool×Bool) (i : Fin 4) : Fin 4 :=
  if i=0 then (if c.1 then 1 else 0)
  else if i=1 then (if c.1 then 0 else 1)
  else if i=2 then (if c.2 then 3 else 2)
  else (if c.2 then 2 else 3)

theorem inv_order (c : Bool×Bool) (i : Fin 4) : order c (order c i)=i := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases i <;> decide

def vertex (c : Bool×Bool) (k : Nat) : Coord := fun i => if (order c i).val<k then 1 else 0

theorem edge_basis (c : Bool×Bool) (k : Fin 4) :
    (fun i => vertex c (k.val+1) i-vertex c k.val i)=axis (order c k) := by
  funext i
  have h : (order c i).val=k.val ↔ i=order c k := by
    constructor
    · intro h
      have hh : order c i=k := Fin.ext h
      have hh' := congrArg (order c) hh
      rwa [inv_order] at hh'
    · intro h
      rw [h,inv_order]
  by_cases hi : (order c i).val=k.val
  · have below : ¬ (order c i).val<k.val := by omega
    have above : (order c i).val<k.val+1 := by omega
    have hk := (h.mp hi).symm
    simp [vertex,axis,hi,hk]
  · have hi' : order c k ≠ i := fun h' => hi (h.mpr h'.symm)
    by_cases hb : (order c i).val<k.val
    · have hba : (order c i).val<k.val+1 := by omega
      simp [vertex,axis,hb,hba,hi']
    · have hba : ¬ (order c i).val<k.val+1 := by omega
      simp [vertex,axis,hb,hba,hi']

/-- Uniform normalized edge basis is a coordinate permutation. This yields
the nonsingular rescaled simplex volume directly; no skinny simplex can be
introduced by scaling this four-element family. -/
theorem edge_basis_inverse (c : Bool×Bool) (coeff : Coord) (k : Fin 4) :
    vertex c (k.val+1) (order c k)-vertex c k.val (order c k)=1 ∧
      (fun i => coeff (order c i)) (order c k)=coeff k := by
  constructor
  · have h := congrFun (edge_basis c k) (order c k)
    simpa [axis] using h
  · change coeff (order c (order c k))=coeff k
    rw [inv_order]

def covector (i : Fin 4) (j : Option (Fin 4)) : Coord :=
  match j with
  | none => axis i
  | some j => fun k => axis i k-axis j k

theorem single_covector (i : Fin 4) :
    d4 (covector i none) (covector i none)=1 ∧
      1≤(d4 tilt (covector i none))^2 := by
  fin_cases i <;> norm_num [d4,covector,axis,tilt]

theorem difference_covector (i j : Fin 4) (ne : i≠j) :
    d4 (covector i (some j)) (covector i (some j))=2 ∧
      1≤(d4 tilt (covector i (some j)))^2 := by
  fin_cases i <;> fin_cases j <;> norm_num [d4,covector,axis,tilt] at *

theorem reference_single_facet (i : Fin 4) :
    dualLorentz (covector i none)<0 ∧
      ∀ x, d4 (covector i none) x=0 → (831/170000:ℝ)*d4 x x≤lorentz x x := by
  obtain ⟨h,u⟩ := single_covector i
  constructor
  · unfold dualLorentz; rw [h,d4_comm]; nlinarith
  · intro x hx
    exact facet_spacelike_with_margin _ _ (by rw [h]; norm_num) (by rw [h] <;> norm_num) u hx

theorem reference_diagonal_facet (i j : Fin 4) (different : i≠j) :
    dualLorentz (covector i (some j))<0 ∧
      ∀ x, d4 (covector i (some j)) x=0 → (831/170000:ℝ)*d4 x x≤lorentz x x := by
  obtain ⟨h,u⟩ := difference_covector i j different
  constructor
  · unfold dualLorentz; rw [h,d4_comm]; nlinarith
  · intro x hx
    exact facet_spacelike_with_margin _ _ (by rw [h]; norm_num) (by rw [h] <;> norm_num) u hx

def quotient (x : Coord) : ℝ×ℝ := (x 1-x 0,x 3-x 2)

/-- Hinge vertices lie in the shared two-plane; two optional vertices of each
cell fall in independent projected quadrants. These are affine vertices of
actual 4-simplices, not freely invented endpoint angles. -/
theorem shared_hinge (c : Bool×Bool) :
    vertex c 0=(![0,0,0,0] : Coord) ∧
    vertex c 2=(![1,1,0,0] : Coord) ∧
    vertex c 4=(![1,1,1,1] : Coord) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> repeat' constructor
  all_goals
    funext i
    fin_cases i <;> norm_num [vertex,order]

theorem fan_quadrants (c : Bool×Bool) :
    quotient (vertex c 1) = (if c.1 then 1 else -1,0) ∧
    quotient (vertex c 3) = (0,if c.2 then 1 else -1) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [vertex,order,quotient]

end
end SAQG.Sections.Gravity.AffineStar

namespace SAQG.Sections.Gravity.AffineStar
noncomputable section

def bary (c : Bool×Bool) (j : Fin 5) (x : Coord) : ℝ :=
  if j=0 then 1-x (order c 0) else
  if j=1 then x (order c 0)-x (order c 1) else
  if j=2 then x (order c 1)-x (order c 2) else
  if j=3 then x (order c 2)-x (order c 3) else
  x (order c 3)

/-- The chosen facet planes really are the faces opposite the indicated
vertices, as checked by their barycentric coordinate functions. -/
theorem bary_at_vertices (c : Bool×Bool) (j k : Fin 5) :
    bary c j (vertex c k.val)=(if j=k then 1 else 0) := by
  fin_cases j <;> fin_cases k <;> norm_num [bary,vertex,inv_order]

theorem bary_total (c : Bool×Bool) (x : Coord) :
    bary c 0 x+bary c 1 x+bary c 2 x+bary c 3 x+bary c 4 x=1 := by
  norm_num [bary]

theorem bary_reconstruct (c : Bool×Bool) (x : Coord) (i : Fin 4) :
    bary c 0 x*vertex c 0 i+bary c 1 x*vertex c 1 i+
    bary c 2 x*vertex c 2 i+bary c 3 x*vertex c 3 i+
    bary c 4 x*vertex c 4 i = x i := by
  have hi := inv_order c i
  generalize e : order c i=k at hi ⊢
  rw [←hi]
  fin_cases k <;> norm_num [bary,vertex,e,inv_order]

def faceN (c : Bool×Bool) (j : Fin 5) : Coord :=
  if j=0 then (fun x => -axis (order c 0) x) else
  if j=1 then covector (order c 0) (some (order c 1)) else
  if j=2 then covector (order c 1) (some (order c 2)) else
  if j=3 then covector (order c 2) (some (order c 3)) else
  axis (order c 3)

theorem dot_axis (i : Fin 4) (x : Coord) : d4 (axis i) x=x i := by
  fin_cases i <;> norm_num [d4,axis]

theorem tangent_faceN (c : Bool×Bool) (j : Fin 5) (x : Coord) :
    d4 (faceN c j) x = bary c j x - (if j=0 then 1 else 0) := by
  have ha : ∀ i j, d4 (covector i (some j)) x = x i-x j := by
    intro i j
    have hx : d4 (covector i (some j)) x=d4 (axis i) x-d4 (axis j) x := by
      simp only [d4,covector]; ring
    rw [hx,dot_axis,dot_axis]
  have hb : d4 (fun i => -axis (order c 0) i) x= -(x (order c 0)) := by
    have hx : d4 (fun i => -axis (order c 0) i) x= -d4 (axis (order c 0)) x := by
      unfold d4; ring
    rw [hx,dot_axis]
  fin_cases j <;> norm_num [faceN,bary,ha,hb,dot_axis]

/-- The uniform margin proved above applies to the actual tangent space of each
affine simplex face. For a tangent displacement normal tests vanish after
subtracting the affine origin. -/
theorem spacelike_actual_face (c : Bool×Bool) (j : Fin 5) (x : Coord)
    (tangent : d4 (faceN c j) x=0) :
    (831/170000:ℝ)*d4 x x≤lorentz x x := by
  have hc : ∀ i j : Fin 4, i≠j → order c i≠order c j := by
    intro i j n he; apply n
    have r:=congrArg (order c) he
    rwa [inv_order,inv_order] at r
  fin_cases j
  · norm_num [faceN] at tangent
    have h : d4 (axis (order c 0)) x=0 := by
      have eq : d4 (fun i => -axis (order c 0) i) x= -d4 (axis (order c 0)) x := by unfold d4; ring
      rw [tangent] at eq; linarith
    exact (reference_single_facet (order c 0)).2 x h
  · exact (reference_diagonal_facet _ _ (hc 0 1 (by decide))).2 x tangent
  · exact (reference_diagonal_facet _ _ (hc 1 2 (by decide))).2 x tangent
  · exact (reference_diagonal_facet _ _ (hc 2 3 (by decide))).2 x tangent
  · exact (reference_single_facet (order c 3)).2 x tangent

/-- Future line is timelike and Lorentz form agrees with the Euclidean
positive form on its whole orthogonal complement. -/
theorem background_signature :
    lorentz tilt tilt<0 ∧
      ∀ x, d4 x tilt=0 → lorentz x x=d4 x x := by
  constructor
  · norm_num [lorentz,d4,tilt]
  · intro x h; simp [lorentz,h]

/-- Finite shapes remain nondegenerate and keep the same scale-normalized
face margin as they are shrunk by any positive mesh size. -/
theorem shape_regular_scale (c : Bool×Bool) (j : Fin 5) (x : Coord) (a : ℝ)
    (tangent : d4 (faceN c j) x=0) :
    (831/170000:ℝ)*d4 (fun i => a*x i) (fun i => a*x i) ≤
      lorentz (fun i => a*x i) (fun i => a*x i) := by
  have h : d4 (faceN c j) (fun i => a*x i)=a*d4 (faceN c j) x := by unfold d4; ring
  exact spacelike_actual_face c j _ (by rw [h,tangent,mul_zero])
end
end SAQG.Sections.Gravity.AffineStar

namespace SAQG.Sections.Gravity.AffineStar
noncomputable section

/-- A compact-coordinate collar with two independent hinge coordinates and one
ray coordinate in a face. This affine chart is generally skew to the induced
rest frame; its Gram/Jacobian comparison with the normalized collar remains a
separate geometric measurement. -/
def axialCollar (c : Bool×Bool) (first : Bool) (u v s : ℝ) : Coord :=
  fun i => u*vertex c 2 i+v*vertex c 4 i+s*vertex c (if first then 1 else 3) i

theorem bary_axialCollar (c : Bool×Bool) (first : Bool) (u v s : ℝ) :
    bary c 0 (axialCollar c first u v s)=1-u-v-s ∧
    bary c 1 (axialCollar c first u v s)=(if first then s else 0) ∧
    bary c 2 (axialCollar c first u v s)=u ∧
    bary c 3 (axialCollar c first u v s)=(if first then 0 else s) ∧
    bary c 4 (axialCollar c first u v s)=v := by
  cases first <;> simp only [bary,axialCollar,vertex,inv_order,Fin.isValue] <;> norm_num <;> ring

/-- The same small chart widths work for every ray in the reference star.
Coordinates 0,2,4 stay strictly positive, avoiding codimension-three strata;
the only relevant facet equality is imposed explicitly. -/
theorem collar_within_face (c : Bool×Bool) (first : Bool) (u v s : ℝ)
    (hu : 1/4≤u ∧ u≤1/3) (hv : 1/4≤v ∧ v≤1/3) (hs : 0≤s ∧ s≤1/8) :
    (∀ j : Fin 5, 0≤bary c j (axialCollar c first u v s)) ∧
    (bary c (if first then 3 else 1) (axialCollar c first u v s)=0) ∧
    (5/24≤bary c 0 (axialCollar c first u v s)) := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := bary_axialCollar c first u v s
  constructor
  · intro j; fin_cases j
    · change 0≤bary c 0 _; rw [e0]; linarith [hu.2,hv.2,hs.2]
    · change 0≤bary c 1 _; rw [e1]; cases first <;> simp [hs.1]
    · change 0≤bary c 2 _; rw [e2]; linarith [hu.1]
    · change 0≤bary c 3 _; rw [e3]; cases first <;> simp [hs.1]
    · change 0≤bary c 4 _; rw [e4]; linarith [hv.1]
  · constructor
    · cases first <;> simp [e1,e3]
    · rw [e0]; linarith [hu.2,hv.2,hs.2]

theorem collars_match_on_hinge (c c' : Bool×Bool) (α β : Bool) (u v : ℝ) :
    axialCollar c α u v 0=axialCollar c' β u v 0 := by
  obtain ⟨_,a,b⟩ := shared_hinge c
  obtain ⟨_,a',b'⟩ := shared_hinge c'
  funext i
  simp [axialCollar,a,b,a',b']

end
end SAQG.Sections.Gravity.AffineStar

namespace SAQG.Sections.Gravity.AffineStar
noncomputable section

def hU : Coord := ![1,1,0,0]
def hV : Coord := ![1,1,1,1]

theorem hinge_gram :
    lorentz hU hU=160991/85000 ∧ lorentz hU hV=24991/17000 ∧
    lorentz hV hV=4591/3400 ∧
    lorentz hU hU*lorentz hV hV-(lorentz hU hV)^2=991/2500 := by
  norm_num [hU,hV,lorentz,d4,tilt]

def projectU (c : Bool×Bool) (first : Bool) : ℝ :=
  if first then (if c.1 then 12928/16847 else 3919/16847)
  else if c.2 then 52883/33694 else -19189/33694
def projectV (c : Bool×Bool) (first : Bool) : ℝ :=
  if first then (if c.1 then -6006/16847 else 6006/16847)
  else if c.2 then -31201/33694 else 64895/33694
def normalRay (c : Bool×Bool) (first : Bool) : Coord :=
  fun i => vertex c (if first then 1 else 3) i
    -projectU c first*hU i-projectV c first*hV i

theorem ray_is_orthogonal (c : Bool×Bool) (first : Bool) :
    lorentz (normalRay c first) hU=0 ∧ lorentz (normalRay c first) hV=0 ∧
    lorentz (normalRay c first) (normalRay c first)=
      (if first then 7923/16847 else 831/33694) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> cases first <;>
    norm_num [normalRay,vertex,order,projectU,projectV,hU,hV,lorentz,d4,tilt]

theorem projection_bounded (c : Bool×Bool) (b : Bool) :
    |projectU c b|≤2 ∧ |projectV c b|≤2 := by
  rcases c with ⟨a,c⟩
  cases a <;> cases c <;> cases b <;> norm_num [projectU,projectV,abs_of_nonneg,abs_of_nonpos]

/-- Rescale the orthogonal ray only to unit size; its length is a constant
positive rational square root on each ray. -/
def rayLen (c : Bool×Bool) (first : Bool) : ℝ :=
  Real.sqrt (lorentz (normalRay c first) (normalRay c first))
def unitConormalRay (c : Bool×Bool) (first : Bool) : Coord :=
  fun i => normalRay c first i/rayLen c first

theorem unit_conormal_matches_face (c : Bool×Bool) (f : Bool) :
    lorentz (unitConormalRay c f) hU=0 ∧ lorentz (unitConormalRay c f) hV=0 ∧
    lorentz (unitConormalRay c f) (unitConormalRay c f)=1 := by
  obtain ⟨rU,rV,rn⟩:=ray_is_orthogonal c f
  have used : 0<lorentz (normalRay c f) (normalRay c f) := by
    rw [rn]; cases f <;> norm_num
  have h : 0<rayLen c f := Real.sqrt_pos.2 used
  have e : (rayLen c f)^2=lorentz (normalRay c f) (normalRay c f) := Real.sq_sqrt used.le
  have outer (x : Coord) :
      lorentz (unitConormalRay c f) x=lorentz (normalRay c f) x / (rayLen c f) := by
    unfold unitConormalRay lorentz d4; ring
  have inner (x : Coord) :
      lorentz x (unitConormalRay c f)=lorentz x (normalRay c f) / (rayLen c f) := by
    unfold unitConormalRay lorentz d4; ring
  exact ⟨by rw [outer,rU,zero_div],by rw [outer,rV,zero_div],by rw [outer,inner,←e]; field_simp⟩

def orthogonalCollar (c : Bool×Bool) (first : Bool) (u v s : ℝ) : Coord :=
  fun i => u*hU i + v*hV i + s*normalRay c first i

/-- Coordinate change from the verified affine face charts to their orthogonal
collar. The actual affine frame moves tangentially by two linear terms;
ignoring them would use the wrong conormal. -/
theorem orthogonal_change (c : Bool×Bool) (first : Bool) (u v s : ℝ) :
    orthogonalCollar c first u v s =
      axialCollar c first (u-s*projectU c first) (v-s*projectV c first) s := by
  obtain ⟨_,hu,hv⟩:=shared_hinge c
  funext i
  rw [show orthogonalCollar c first u v s i = u*hU i+v*hV i+s*normalRay c first i by rfl]
  simp [normalRay,axialCollar,hu,hv,hU,hV]
  ring

/-- A uniform rectangular box in the hinge interior can be extruded along the
actual orthogonal normal ray, with explicit common displacement margins. -/
theorem orthogonal_collar_in_mesh (c : Bool×Bool) (f : Bool) (u v s : ℝ)
    (hu : 9/32≤u ∧ u≤5/16) (hv : 9/32≤v ∧ v≤5/16) (hs : 0≤s ∧ s≤1/128) :
    (∀ j : Fin 5, 0≤bary c j (orthogonalCollar c f u v s)) ∧
    bary c (if f then 3 else 1) (orthogonalCollar c f u v s)=0 := by
  obtain ⟨A,B⟩:=projection_bounded c f
  have ub (x : ℝ) (hx : |x|≤2) : -(1/64:ℝ)≤s*x ∧ s*x≤1/64 := by
    rw [abs_le] at hx
    have l := mul_le_mul_of_nonneg_left hx.1 hs.1
    have h := mul_le_mul_of_nonneg_left hx.2 hs.1
    constructor <;> nlinarith [hs.2]
  obtain ⟨lA,hA⟩ := ub _ A
  obtain ⟨lB,hB⟩ := ub _ B
  rw [orthogonal_change]
  obtain ⟨h₁,h₂,_⟩ := collar_within_face c f (u-s*projectU c f) (v-s*projectV c f) s
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
    ⟨by linarith [hv.1],by linarith [hv.2]⟩
    ⟨hs.1,by linarith [hs.2]⟩
  exact ⟨h₁,h₂⟩
end
end SAQG.Sections.Gravity.AffineStar
