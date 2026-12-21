import Causal.QuadraticGluing
import Causal.NormalAngle
import Mathlib.Tactic
namespace SAQG.Causal
open Matrix Filter
open scoped BigOperators
noncomputable section
inductive TentVertex | old | new | shell (i : Link) deriving DecidableEq
def shellFace (cap : Bool) (missing : Fin 3) : Finset Link :=
  (if missing=0 then {Link.E₂, Link.E₃} else if missing=1 then
    {Link.E₁, Link.E₃} else {Link.E₁, Link.E₂}) ∪ {if cap then Link.U else Link.V}
def tentSimplex (cap : Bool) (missing : Fin 3) : Finset TentVertex :=
  {TentVertex.old, TentVertex.new} ∪ (shellFace cap missing).image TentVertex.shell
theorem tent_simplex_has_five_vertices (cap : Bool) (missing : Fin 3) :
    (tentSimplex cap missing).card=5 := by revert cap missing; decide
theorem no_tent_simplex_contains_both_poles (cap : Bool) (missing : Fin 3) :
    ¬(TentVertex.shell Link.U ∈ tentSimplex cap missing ∧
      TentVertex.shell Link.V ∈ tentSimplex cap missing) := by revert cap missing; decide
theorem direct_opposite_poles_zero
    (localHessian : Bool → Fin 3 → TentVertex → TentVertex → ℝ)
    (locality : ∀ c atv i j, i ∉ tentSimplex c atv ∨ j ∉ tentSimplex c atv →
      localHessian c atv i j = 0) :
    (∑ c : Bool, ∑ atv : Fin 3, localHessian c atv (.shell .U) (.shell .V)) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  apply Finset.sum_eq_zero
  intro atv _
  exact locality c atv _ _ (not_and_or.mp (no_tent_simplex_contains_both_poles c atv))
structure WedgeDelta where
  u : ℝ
  old : LinkData ℝ
  new : LinkData ℝ
def WedgeDelta.uAt (D : ℝ) (v : WedgeDelta) (t : ℝ) : ℝ := D^2+t*v.u
def WedgeDelta.mOld (x d : LinkData ℝ) (v : WedgeDelta) (t : ℝ) (i : Link) : ℝ :=
  (d i)^2+(x i)^2+t*v.old i
def WedgeDelta.mNew (D : ℝ) (x d : LinkData ℝ) (v : WedgeDelta) (t : ℝ) (i : Link) : ℝ :=
  (d i)^2+(x i+D)^2+t*v.new i
def WedgeDelta.bAt (D : ℝ) (x d : LinkData ℝ) (v : WedgeDelta) (i : Link) (t : ℝ) : ℝ :=
  (v.uAt D t+v.mOld x d t i-v.mNew D x d t i)/(2*Real.sqrt (v.uAt D t))
def WedgeDelta.gramAt (D : ℝ) (x d : LinkData ℝ) (shellSq : Link→Link→ℝ)
    (v : WedgeDelta) (i j : Link) (t : ℝ) : ℝ :=
  (v.mOld x d t i+v.mOld x d t j-shellSq i j)/2-v.bAt D x d i t*v.bAt D x d j t
def symdyad (x y : LinkData ℝ) (i j : Link) : ℝ := (x i*y j+y i*x j)/2
def shiftedTip (D : ℝ) (x : LinkData ℝ) : LinkData ℝ := fun i => x i+D
theorem WedgeDelta.bAt_zero (D : ℝ) (hD : 0<D) (x d : LinkData ℝ) (v : WedgeDelta) (i : Link) :
    v.bAt D x d i 0=-x i := by
  unfold bAt uAt mOld mNew
  simp only [zero_mul, add_zero, Real.sqrt_sq hD.le]
  field_simp
  ring
theorem WedgeDelta.bAt_derivative_zero (D : ℝ) (hD : 0<D) (x d : LinkData ℝ)
    (v : WedgeDelta) (i : Link) :
    HasDerivAt (v.bAt D x d i) ((v.u+v.old i-v.new i)/(2*D)+x i*v.u/(2*D^2)) 0 := by
  have c (r a : ℝ) : HasDerivAt (fun t : ℝ => r+t*a) a 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add r
  have a := c (D^2) v.u
  have b := c ((d i)^2+(x i)^2) (v.old i)
  have q := c ((d i)^2+(x i+D)^2) (v.new i)
  have p := (a.sqrt (by simp only [zero_mul,add_zero]; positivity)).const_mul 2
  have h := ((a.add b).sub q).div p (by simp [Real.sqrt_sq hD.le, hD.ne'])
  unfold bAt mOld mNew uAt
  convert h using 1
  simp only [Pi.add_apply,Pi.sub_apply,zero_mul,add_zero,Real.sqrt_sq hD.le]
  field_simp
  ring
theorem WedgeDelta.gram_derivative_all (D : ℝ) (hD : 0<D)
    (x d : LinkData ℝ) (shellSq : Link→Link→ℝ) (v : WedgeDelta) (i j : Link) :
    HasDerivAt (v.gramAt D x d shellSq i j)
      (v.u*symdyad x (shiftedTip D x) i j / D^2 +
       symdyad v.old (shiftedTip D x) i j / D - symdyad v.new x i j / D) 0 := by
  have c (r a : ℝ) : HasDerivAt (fun t : ℝ => r+t*a) a 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const a).const_add r
  have ai := c ((d i)^2+(x i)^2) (v.old i)
  have aj := c ((d j)^2+(x j)^2) (v.old j)
  have qi := v.bAt_derivative_zero D hD x d i
  have qj := v.bAt_derivative_zero D hD x d j
  have hd := ((((ai.add aj).sub_const (shellSq i j)).div_const 2).sub (qi.mul qj))
  unfold gramAt mOld
  convert hd using 1
  rw [v.bAt_zero D hD x d i,v.bAt_zero D hD x d j]
  unfold symdyad shiftedTip
  field_simp
  ring
def wedgeProjection (G : Link→Link→ℝ) (i j k : Link) : ℝ := G j k-G j i*G i k/G i i
def wedgeProjectionVariation (G Δ : Link→Link→ℝ) (i j k : Link) : ℝ :=
  Δ j k-(Δ j i*G i k+G j i*Δ i k)/G i i+G j i*G i k*Δ i i/(G i i)^2
def hatColumn (G : Link→Link→ℝ) (i : Link) (r : LinkData ℝ) : LinkData ℝ :=
  fun j => r j-G j i*r i/G i i
theorem projected_gram_derivative (G : ℝ→Link→Link→ℝ) (Δ : Link→Link→ℝ)
    (i j k : Link) (h : G 0 i i ≠ 0)
    (DG : ∀ m n, HasDerivAt (fun t => G t m n) (Δ m n) 0) :
    HasDerivAt (fun t => wedgeProjection (G t) i j k)
      (wedgeProjectionVariation (G 0) Δ i j k) 0 := by
  have g := (DG j k).sub (((DG j i).mul (DG i k)).div (DG i i) h)
  unfold wedgeProjection wedgeProjectionVariation
  convert g using 1
  simp only [Pi.mul_apply]
  field_simp
  ring
theorem projected_variation_rank_one (G : Link→Link→ℝ) (r s : LinkData ℝ)
    (i j k : Link) (Gii : G i i ≠ 0) (sym : G i k=G k i) :
    wedgeProjectionVariation G (symdyad r s) i j k= symdyad (hatColumn G i r) (hatColumn G i s) j k := by
  unfold wedgeProjectionVariation symdyad hatColumn
  rw [sym]
  field_simp
  ring


set_option maxHeartbeats 800000 in
theorem WedgeDelta.signed_angle_chain (D : ℝ) (hD : 0<D)
    (x d : LinkData ℝ) (shellSq : Link→Link→ℝ) (v : WedgeDelta) (i j k : Link)
    (θ : ℝ → ℝ) {dθ sign ρ vol : ℝ}
    (hρ : 0<ρ) (hvol : 0<vol)
    (hne : v.gramAt D x d shellSq i i 0 ≠ 0)
    (hj : 0<wedgeProjection (fun m n => v.gramAt D x d shellSq m n 0) i j j)
    (hk : 0<wedgeProjection (fun m n => v.gramAt D x d shellSq m n 0) i k k)
    (Dθ : HasDerivAt θ dθ 0)
    (branch : (fun p => sign*Real.cosh (θ p)) =ᶠ[nhds (0:ℝ)] (fun p =>
      normalizeGram (wedgeProjection (fun m n => v.gramAt D x d shellSq m n p) i j j)
        (wedgeProjection (fun m n => v.gramAt D x d shellSq m n p) i k k)
        (wedgeProjection (fun m n => v.gramAt D x d shellSq m n p) i j k)))
    (orientation : -(√(wedgeProjection (fun m n => v.gramAt D x d shellSq m n 0) i j j)*
          √(wedgeProjection (fun m n => v.gramAt D x d shellSq m n 0) i k k))*sign*
          Real.sinh (θ 0) = vol/ρ) :
    let G := fun m n => v.gramAt D x d shellSq m n 0
    let Δ := fun m n => v.u*symdyad x (shiftedTip D x) m n /D^2+
         symdyad v.old (shiftedTip D x) m n/D-symdyad v.new x m n/D
    dθ = -(ρ/vol)*bracket (wedgeProjection G i j j) (wedgeProjection G i k k)
        (wedgeProjection G i j k) (wedgeProjectionVariation G Δ i j j)
        (wedgeProjectionVariation G Δ i k k) (wedgeProjectionVariation G Δ i j k) := by
  dsimp only
  let g : ℝ→Link→Link→ℝ := fun t m n => v.gramAt D x d shellSq m n t
  let Δ : Link→Link→ℝ := fun m n => v.u*symdyad x (shiftedTip D x) m n/D^2+
    symdyad v.old (shiftedTip D x) m n/D-symdyad v.new x m n/D
  have gd : ∀ m n, HasDerivAt (fun t => g t m n) (Δ m n) 0 :=
    v.gram_derivative_all D hD x d shellSq
  have Djj := projected_gram_derivative g Δ i j j hne gd
  have Dkk := projected_gram_derivative g Δ i k k hne gd
  have Djk := projected_gram_derivative g Δ i j k hne gd
  exact wedge_angle_derivative (u:=fun t=>wedgeProjection (g t) i j j)
    (v:=fun t=>wedgeProjection (g t) i k k) (g:=fun t=>wedgeProjection (g t) i j k)
    (θ:=θ) hj hk hρ hvol Djj Dkk Djk Dθ branch orientation

structure DevelopedWedge where
  geom : StepGeometry ℝ
  projLength : LinkData ℝ
  along : LinkData ℝ
  shellSq : Link→Link→ℝ
  equator_zero : equatorSum along = 0
  poles_zero : poleSum along = 0
def DevelopedWedge.xColumn (W : DevelopedWedge) : LinkData ℝ :=
  tipColumn W.geom.sqrtA W.geom.x W.along
def DevelopedWedge.yColumn (W : DevelopedWedge) : LinkData ℝ :=
  tipColumn W.geom.sqrtA W.geom.y W.along
theorem DevelopedWedge.shifted_column (W : DevelopedWedge) :
    shiftedTip W.geom.D W.xColumn = W.yColumn := by
  funext i
  unfold shiftedTip xColumn yColumn tipColumn StepGeometry.D
  ring
theorem DevelopedWedge.gram_chain (W : DevelopedWedge) (v : WedgeDelta) (i j : Link) :
    HasDerivAt (v.gramAt W.geom.D W.xColumn W.projLength W.shellSq i j)
      (v.u*symdyad W.xColumn W.yColumn i j / W.geom.D^2 +
       symdyad v.old W.yColumn i j / W.geom.D -
       symdyad v.new W.xColumn i j / W.geom.D) 0 := by
  simpa only [W.shifted_column] using
    v.gram_derivative_all W.geom.D W.geom.D_pos W.xColumn W.projLength W.shellSq i j
def DevelopedWedge.poleRow (W : DevelopedWedge) (v : WedgeDelta) : ℝ :=
  (v.u*W.geom.contractAngle W.xColumn W.yColumn)/W.geom.D^2 +
    W.geom.contractAngle v.old W.yColumn/W.geom.D -
    W.geom.contractAngle v.new W.xColumn/W.geom.D
theorem DevelopedWedge.row_as_forces (W : DevelopedWedge) (v : WedgeDelta) :
    W.poleRow v = W.geom.Huu*v.u +
      W.geom.contractAngle v.old W.yColumn/W.geom.D -
      W.geom.contractAngle v.new W.xColumn/W.geom.D := by
  have h := W.geom.angle_row_uu W.along W.equator_zero W.poles_zero
  change W.geom.contractAngle W.xColumn W.yColumn/W.geom.D^2=W.geom.Huu at h
  unfold poleRow
  rw [mul_div_assoc,h]
  ring

def DevelopedWedge.tentAction (W : DevelopedWedge)
    (outerQuadratic : LinkData ℝ → LinkData ℝ → ℝ)
    (p : ℝ) (x y : LinkData ℝ) : ℝ :=
  outerQuadratic x y + W.geom.Huu*p^2/2 + p*W.poleRow ⟨0,x,y⟩
def DevelopedWedge.poleSolution (W : DevelopedWedge) (x y : LinkData ℝ) : ℝ :=
  -(W.poleRow ⟨0,x,y⟩)/W.geom.Huu
theorem DevelopedWedge.action_derivative (W : DevelopedWedge)
    (boundary : LinkData ℝ → LinkData ℝ → ℝ) (p : ℝ) (x y : LinkData ℝ) :
    HasDerivAt (fun t => W.tentAction boundary t x y) (W.poleRow ⟨p,x,y⟩) p := by
  have h := ((((hasDerivAt_id p).pow 2).const_mul W.geom.Huu).div_const 2).add
      ((hasDerivAt_id p).mul_const (W.poleRow ⟨0,x,y⟩))
  have q := h.const_add (boundary x y)
  unfold tentAction
  convert q using 1
  · funext t
    simp only [Pi.add_apply,Pi.pow_apply,id]
    ring
  · simp only [W.row_as_forces,id]
    norm_num
    ring
theorem DevelopedWedge.action_stationary (W : DevelopedWedge)
    (boundary : LinkData ℝ → LinkData ℝ → ℝ) (p : ℝ) (x y : LinkData ℝ) :
    deriv (fun t => W.tentAction boundary t x y) p=0 ↔ p=W.poleSolution x y := by
  rw [(W.action_derivative boundary p x y).deriv,W.row_as_forces]
  unfold poleSolution
  rw [W.row_as_forces]
  have h : W.geom.Huu ≠ 0 := W.geom.Huu_neg.ne
  field_simp
  constructor <;> intro he <;> linarith
theorem DevelopedWedge.tent_schur_action (W : DevelopedWedge)
    (boundary : LinkData ℝ → LinkData ℝ → ℝ) (x y : LinkData ℝ) :
    W.tentAction boundary (W.poleSolution x y) x y =
      boundary x y - (W.poleRow ⟨0,x,y⟩)^2/(2*W.geom.Huu) := by
  unfold tentAction poleSolution
  have h : W.geom.Huu ≠ 0 := W.geom.Huu_neg.ne
  field_simp
  ring
theorem DevelopedWedge.nonzero_boundary_witness (W : DevelopedWedge)
    (B : LinkData ℝ→LinkData ℝ→ℝ) :
    ∃ B' : LinkData ℝ→LinkData ℝ→ℝ,
      (∀ p x y, deriv (fun t => W.tentAction B' t x y) p =
        deriv (fun t => W.tentAction B t x y) p) ∧
      W.tentAction B' (W.poleSolution (unitLink .U) 0) (unitLink .U) 0 ≠
        W.tentAction B (W.poleSolution (unitLink .U) 0) (unitLink .U) 0 := by
  refine ⟨fun x y => B x y+(x .U)^2, ?_, ?_⟩
  · intro p x y
    rw [(W.action_derivative _ p x y).deriv,(W.action_derivative _ p x y).deriv]
  · simp only [W.tent_schur_action]
    have hu : (unitLink (K:=ℝ) .U) .U=1 := by simp [unitLink]
    rw [hu]
    have h : (0:ℝ)<1 := zero_lt_one
    intro he
    linarith

def cutAttach (p : ℝ) (pole : Link) (z : CutCoordinates) : LinkData ℝ :=
  fun i => tipDifferential p ⟨z 0,z 1,z 2,z 3⟩ i + p*z 4*unitLink pole i
theorem cutAttach_quotient (p : ℝ) (hp : p≠0) (pole : Link)
    (which : pole=Link.U ∨ pole=Link.V) (z : CutCoordinates) :
    physicalQ p (cutAttach p pole z) = z 4 := by
  rcases which with h | h <;> subst pole <;>
    simp [physicalQ,gaugeInvariant,poleSum,equatorSum,cutAttach,tipDifferential,unitLink]
  all_goals field_simp
  all_goals ring
def coordinatePairing (a x : CutCoordinates) : ℝ := ∑ i, x i*a i
def schurBlock (A : Matrix (Fin 5) (Fin 5) ℝ)
    (u v : CutCoordinates) (pole : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => A i j-u i*v j/pole
theorem schur_block_action (A : Matrix (Fin 5) (Fin 5) ℝ)
    (r s x y : CutCoordinates) (pole : ℝ) :
    bilinearCut (schurBlock A r s pole) x y =
      bilinearCut A x y - coordinatePairing r x*coordinatePairing s y/pole := by
  let F := fun i j : Fin 5 => x i*A i j*y j
  let G := fun i j : Fin 5 => (x i*r i)*(y j*s j)/pole
  calc
    _ = ∑ i, ∑ j, (F i j-G i j) := by
      unfold bilinearCut
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change x i*(A i j-r i*s j/pole)*y j=F i j-G i j
      unfold F G
      ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib]
      unfold F G bilinearCut coordinatePairing
      congr 1
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]

def eliminateEndpointHessian (A : EndpointQuadratic) (r s : CutCoordinates) (pole : ℝ) :
    EndpointQuadratic where
  incoming := schurBlock A.incoming r r pole
  outgoing := schurBlock A.outgoing s s pole
  mixed := schurBlock A.mixed r s pole
  incoming_sym := by
    ext i j
    have hs := congrFun (congrFun A.incoming_sym i) j
    change A.incoming j i = A.incoming i j at hs
    change A.incoming j i-r j*r i/pole=A.incoming i j-r i*r j/pole
    rw [hs,mul_comm (r j) (r i)]
  outgoing_sym := by
    ext i j
    have hs := congrFun (congrFun A.outgoing_sym i) j
    change A.outgoing j i = A.outgoing i j at hs
    change A.outgoing j i-s j*s i/pole=A.outgoing i j-s i*s j/pole
    rw [hs,mul_comm (s j) (s i)]
theorem schur_endpoint_action (A : EndpointQuadratic) (r s x y : CutCoordinates) (pole : ℝ) :
    stepQuadratic (eliminateEndpointHessian A r s pole) x y =
      stepQuadratic A x y - (coordinatePairing r x+coordinatePairing s y)^2/(2*pole) := by
  unfold stepQuadratic eliminateEndpointHessian
  simp only [schur_block_action]
  by_cases h : pole=0
  · simp [h]
  · field_simp
    ring
private theorem unit_cut_four (p : ℝ) (j : Link) :
    cutAttach p j (coordinateImpulse 4) = fun i => p*unitLink j i := by
  funext i
  cases i <;> norm_num [cutAttach,coordinateImpulse,tipDifferential]
def DevelopedWedge.oldCovector (W : DevelopedWedge) (j : Fin 5) : ℝ :=
  W.poleRow ⟨0,cutAttach W.geom.x .U (coordinateImpulse j),0⟩
def DevelopedWedge.newCovector (W : DevelopedWedge) (j : Fin 5) : ℝ :=
  W.poleRow ⟨0,0,cutAttach W.geom.y .V (coordinateImpulse j)⟩
private theorem contract_zero_left (W : DevelopedWedge) (r : LinkData ℝ) :
    W.geom.contractAngle 0 r=0 := by simp [StepGeometry.contractAngle,equatorSum,poleSum]
private theorem contract_scales_left (W : DevelopedWedge) (p : ℝ) (r s : LinkData ℝ) :
    W.geom.contractAngle (fun i=>p*r i) s=p*W.geom.contractAngle r s := by
  simp [StepGeometry.contractAngle,equatorSum,poleSum,div_eq_mul_inv]
  ring
theorem DevelopedWedge.oldCovector_physical (W : DevelopedWedge) :
    W.oldCovector 4=W.geom.x*W.geom.HuU := by
  unfold oldCovector
  rw [W.row_as_forces,unit_cut_four]
  change W.geom.Huu*0+W.geom.contractAngle (fun i => W.geom.x*unitLink .U i) W.yColumn/W.geom.D -
    W.geom.contractAngle 0 W.xColumn/W.geom.D = _
  rw [mul_zero,zero_add,contract_zero_left,zero_div,sub_zero,contract_scales_left,mul_div_assoc]
  exact congrArg (W.geom.x*·) (W.geom.angle_row_uU W.along W.equator_zero W.poles_zero)
theorem DevelopedWedge.newCovector_physical (W : DevelopedWedge) :
    W.newCovector 4=W.geom.y*W.geom.HuV := by
  unfold newCovector
  rw [W.row_as_forces,unit_cut_four]
  change W.geom.Huu*0+W.geom.contractAngle 0 W.yColumn/W.geom.D -
    W.geom.contractAngle (fun i => W.geom.y*unitLink .V i) W.xColumn/W.geom.D = _
  rw [mul_zero,zero_add,contract_zero_left,zero_div,zero_sub,contract_scales_left,mul_div_assoc, ← mul_neg]
  exact congrArg (W.geom.y*·) (W.geom.angle_row_uV W.along W.equator_zero W.poles_zero)
def DevelopedWedge.reducedHessian (W : DevelopedWedge) (A : EndpointQuadratic) :
    EndpointQuadratic := eliminateEndpointHessian A W.oldCovector W.newCovector W.geom.Huu
theorem DevelopedWedge.physical_entry (W : DevelopedWedge) (A : EndpointQuadratic)
    (locality : A.mixed 4 4=0) :
    (W.reducedHessian A).mixed 4 4 = W.geom.x*W.geom.y*W.geom.mixed := by
  change A.mixed 4 4-W.oldCovector 4*W.newCovector 4/W.geom.Huu =
    W.geom.x*W.geom.y*(-(W.geom.HuU*W.geom.HuV)/W.geom.Huu)
  rw [locality,W.oldCovector_physical,W.newCovector_physical]
  simp only [div_eq_mul_inv]
  ring
theorem DevelopedWedge.finite_action_to_kernel (W : DevelopedWedge)
    (P A N : EndpointQuadratic) (locality : A.mixed 4 4=0)
    (before : ∀ x y z : CutCoordinates, x 4=y 4 → y 4=z 4 →
      middleStationary P (W.reducedHessian A) x y z)
    (after : ∀ x y z : CutCoordinates, x 4=y 4 → y 4=z 4 →
      middleStationary (W.reducedHessian A) N x y z)
    (x y : CutCoordinates) :
    let R := W.reducedHessian A
    stepQuadratic R x y =
      incomingPhase R x + outgoingPhase R y + (y 4-x 4)^2/(2*W.geom.tau) := by
  dsimp only
  have r := mixed_is_physical_only P (W.reducedHessian A) N before after
  rw [separates_into_endpoint_phases _ x y r, W.physical_entry A locality]
  have hm : W.geom.x*W.geom.y*W.geom.mixed ≠ 0 := mul_ne_zero (mul_ne_zero W.geom.x_pos.ne'
    (W.geom.x_pos.trans W.geom.ordered).ne') W.geom.mixed_neg.ne
  unfold StepGeometry.tau
  field_simp
  ring
#print axioms WedgeDelta.gram_derivative_all
#print axioms WedgeDelta.signed_angle_chain
#print axioms DevelopedWedge.action_stationary
#print axioms DevelopedWedge.tent_schur_action
#print axioms DevelopedWedge.nonzero_boundary_witness
#print axioms DevelopedWedge.finite_action_to_kernel
end
end SAQG.Causal

