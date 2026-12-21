import Causal.ClosedStarSignedCircuit
import Causal.ActualMiddleTurnFirstJet

/-! Actual closed-star normal frame signs along the same flat path,
now at a single step. A short exact cofactor expansion supplies the
full pole-width scaling; the symbolic finite shell tables then certify
each prescribed circuit on a neighborhood. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology Matrix BigOperators
noncomputable section
set_option maxHeartbeats 250000

structure ActualFlatClosedStep where
  lo : ℝ
  hi : ℝ
  Q : ℝ
  zlo : TipDirections
  zhi : TipDirections

namespace ActualFlatClosedStep

def point (D : ActualFlatClosedStep) (t : ℝ) : TentVertex→FlatWardVector :=
  actualFlatMiddleStepPoint D.lo D.hi D.Q D.zlo D.zhi t

def chord (D : ActualFlatClosedStep) (t : ℝ) (i : TentVertex) : FlatWardVector :=
  D.point t i-D.point t .old

def shell (D : ActualFlatClosedStep) (i : Link) (t : ℝ) : FlatWardVector := D.chord t (.shell i)
def pole (D : ActualFlatClosedStep) (t : ℝ) : FlatWardVector := D.chord t .new

def sq (D : ActualFlatClosedStep) (t : ℝ) : TentVertex→TentVertex→ℝ :=
  fun i j => flatWardSquaredEdge (D.point t i) (D.point t j)

def frame (D : ActualFlatClosedStep) (c r s : Link) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  middleAmbientFrame (D.pole t) (D.shell c t) (D.shell r t) (D.shell s t)

theorem sq_initial (D : ActualFlatClosedStep) : D.sq 0=referenceVaried (heightRegistration D.lo D.hi) :=
  funext fun i => funext fun j => actual_middle_flat_step_sq_initial _ _ _ _ _ i j

theorem chord_continuous (D : ActualFlatClosedStep) (i : TentVertex) :
    Continuous (fun t => D.chord t i) := by
  have H (j : TentVertex) : Continuous (fun t => D.point t j) := by
    cases j <;> unfold point actualFlatMiddleStepPoint flatWardTip flatWardShell <;> fun_prop
  exact (H i).sub (H .old)

private theorem closed_sparse_det (x p : ℝ) (a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : ℝ) :
    (middleAmbientFrame (x-p,0,0,0) (-p,a₁,a₂,a₃) (-p,b₁,b₂,b₃) (-p,c₁,c₂,c₃)).det =
      (x-p)*(!![a₁,b₁,c₁;a₂,b₂,c₂;a₃,b₃,c₃] : Matrix (Fin 3) (Fin 3) ℝ).det := by
  let M := middleAmbientFrame (x-p,0,0,0) (-p,a₁,a₂,a₃) (-p,b₁,b₂,b₃) (-p,c₁,c₂,c₃)
  have H : M.submatrix (0:Fin 4).succAbove Fin.succ =
      (!![a₁,b₁,c₁;a₂,b₂,c₂;a₃,b₃,c₃] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have m0 : M 0 0=x-p := rfl
  have m1 : M 1 0=0 := rfl
  have m2 : M 2 0=0 := rfl
  have m3 : M 3 0=0 := rfl
  change M.det=_
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_four,m0,m1,m2,m3,H]
  norm_num

theorem frame_det_at_zero (D : ActualFlatClosedStep) (c r s : Link) :
    (D.frame c r s 0).det=(D.hi-D.lo)*middleShellOrientedVolume c r s := by
  have A (k : Link) : (actualShellVector k).1=0 := by cases k <;> rfl
  unfold frame pole shell chord point actualFlatMiddleStepPoint middleShellOrientedVolume
  simp only [flat_ward_tip_at_zero,flat_ward_shell_at_zero]
  have E (w : FlatWardVector) (h : w.1=0) :
      w-(D.lo,0,0,0)=(-D.lo,w.2.1,w.2.2.1,w.2.2.2) := by
    ext <;> simp [h]
  have F : ((D.hi,0,0,0):FlatWardVector)-(D.lo,0,0,0)=(D.hi-D.lo,0,0,0) := by
    ext <;> simp
  rw [F,E _ (A c),E _ (A r),E _ (A s)]
  exact closed_sparse_det _ _ _ _ _ _ _ _ _ _ _

private theorem coord_cont {f : ℝ→FlatWardVector} (F : Continuous f) (i : Fin 4) :
    Continuous (fun t => middleAmbientCoord (f t) i) := by
  fin_cases i
  · exact F.fst
  · exact F.snd.fst
  · exact F.snd.snd.fst
  · exact F.snd.snd.snd

theorem frame_det_continuous (D : ActualFlatClosedStep) (c r s : Link) :
    Continuous (fun t => (D.frame c r s t).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases j
  · exact coord_cont (D.chord_continuous .new) i
  · exact coord_cont (D.chord_continuous (.shell c)) i
  · exact coord_cont (D.chord_continuous (.shell r)) i
  · exact coord_cont (D.chord_continuous (.shell s)) i

/-- The three cyclic polar determinants keep one nonzero orientation. -/
theorem polar_circuit_near (D : ActualFlatClosedStep) (W : D.lo<D.hi) (b : Bool) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let c := starPole b
      let r := northEquator 0
      let s := northEquator 1
      let z := northEquator 2
      0<(D.frame c r s t).det*(D.frame c s z t).det ∧
      0<(D.frame c r s t).det*(D.frame c z r t).det := by
  let c := starPole b
  let r := northEquator 0
  let s := northEquator 1
  let z := northEquator 2
  obtain ⟨A,B,C⟩ := actual_closed_polar_oriented_shell_circuit b
  let k := middleShellOrientedVolume c r s
  have K : k≠0 := by
    have K2 : k^2=1 := A
    intro h
    simp only [h,zero_pow (by decide : (2:ℕ)≠0),zero_ne_one] at K2
  have P : 0<((D.hi-D.lo)*k)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (sub_pos.mpr W).ne' K)
  have I : 0<(D.frame c r s 0).det*(D.frame c s z 0).det := by
    rw [D.frame_det_at_zero,D.frame_det_at_zero,B]
    exact (pow_two ((D.hi-D.lo)*k)) ▸ P
  have J : 0<(D.frame c r s 0).det*(D.frame c z r 0).det := by
    rw [D.frame_det_at_zero,D.frame_det_at_zero,C]
    exact (pow_two ((D.hi-D.lo)*k)) ▸ P
  exact (((D.frame_det_continuous c r s).mul (D.frame_det_continuous c s z)).continuousAt.eventually
      (eventually_gt_nhds I)).and
    (((D.frame_det_continuous c r s).mul (D.frame_det_continuous c z r)).continuousAt.eventually
      (eventually_gt_nhds J))

/-- The four equatorial closed incidences carry the same two-plus,
two-minus oriented pattern as the glued boundary cones. -/
theorem equatorial_circuit_near (D : ActualFlatClosedStep) (W : D.lo<D.hi) (h : Fin 3) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      let c := northEquator h
      let x := otherEquator h true
      let y := otherEquator h false
      let a := starPole false
      let b := starPole true
      (D.frame c x a t).det*(D.frame c x b t).det<0 ∧
      (D.frame c x a t).det*(D.frame c y a t).det<0 ∧
      0<(D.frame c x a t).det*(D.frame c y b t).det := by
  let c := northEquator h
  let x := otherEquator h true
  let y := otherEquator h false
  let a := starPole false
  let b := starPole true
  obtain ⟨A,B,C,E⟩ := actual_closed_equator_oriented_shell_circuit h
  let k := middleShellOrientedVolume c x a
  let Q := (D.hi-D.lo)*k
  have K : k≠0 := by
    have K2 : k^2=1 := A
    intro h
    simp only [h,zero_pow (by decide : (2:ℕ)≠0),zero_ne_one] at K2
  have P : 0<Q^2 := sq_pos_of_ne_zero (mul_ne_zero (sub_pos.mpr W).ne' K)
  have I : (D.frame c x a 0).det*(D.frame c x b 0).det<0 := by
    rw [D.frame_det_at_zero,D.frame_det_at_zero,B]
    change Q*((D.hi-D.lo)*(-k))<0
    rw [show Q*((D.hi-D.lo)*(-k))=-(Q^2) by unfold Q; ring]
    exact neg_lt_zero.mpr P
  have J : (D.frame c x a 0).det*(D.frame c y a 0).det<0 := by
    rw [D.frame_det_at_zero,D.frame_det_at_zero,C]
    change Q*((D.hi-D.lo)*(-k))<0
    rw [show Q*((D.hi-D.lo)*(-k))=-(Q^2) by unfold Q; ring]
    exact neg_lt_zero.mpr P
  have F : 0<(D.frame c x a 0).det*(D.frame c y b 0).det := by
    rw [D.frame_det_at_zero,D.frame_det_at_zero,E]
    exact (pow_two Q) ▸ P
  exact (((D.frame_det_continuous c x a).mul (D.frame_det_continuous c x b)).continuousAt.eventually
      (eventually_lt_nhds I)).and
    ((((D.frame_det_continuous c x a).mul (D.frame_det_continuous c y a)).continuousAt.eventually
      (eventually_lt_nhds J)).and
    (((D.frame_det_continuous c x a).mul (D.frame_det_continuous c y b)).continuousAt.eventually
      (eventually_gt_nhds F)))

end ActualFlatClosedStep

#print axioms ActualFlatClosedStep.frame_det_at_zero
#print axioms ActualFlatClosedStep.polar_circuit_near
#print axioms ActualFlatClosedStep.equatorial_circuit_near
end
end SAQG.Causal.FacetTransport
