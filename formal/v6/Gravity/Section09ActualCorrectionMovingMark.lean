import Gravity.Section09ActualCorrectionDirectionalJet
import Gravity.MaterialActualNativeJointCovectors

/-! The exact native angular mark when the history X itself varies.
The material covectors are evaluated on (X,D_y X), and axial directions
are D_t X,D_z X, not fixed arbitrary ambient columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 875000
open Set Matrix Filter
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
attribute [local irreducible] movingActualMark

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def actualMovingMarkJet (X : H→MovingInput) (dy : H) (q : H) : MovingInput×MovingInput :=
  (X q,fderiv ℝ X q dy)

def actualMovingMarkP (p : ChartParameters) (X : H→MovingInput) (dy : H) (q : H) :
    MovingInput→L[ℝ]ℝ := covectorP (movingActualMark p) (actualMovingMarkJet X dy q)

def actualMovingMarkS (p : ChartParameters) (X : H→MovingInput) (dy : H) (q : H) :
    MovingInput→L[ℝ]ℝ := covectorS (movingActualMark p) (actualMovingMarkJet X dy q)

def actualMovingMarkQ (p : ChartParameters) (X : H→MovingInput) (dy : H) (q : H) :
    MovingInput→L[ℝ]ℝ :=
  actualMovingMarkS p X dy q-fderiv ℝ (actualMovingMarkP p X dy) q dy

def actualMovingMarkResponse (p : ChartParameters) (X W : H→MovingInput) (dy : H) (q : H) : ℝ :=
  actualMovingMarkS p X dy q (W q) + actualMovingMarkP p X dy q (fderiv ℝ W q dy)

def actualMovingMarkAxialDet (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (q : H) : ℝ :=
  let P := actualMovingMarkP p X (d 3) q
  let Q := actualMovingMarkQ p X (d 3) q
  let Xt := fderiv ℝ X q (d 0)
  let Xz := fderiv ℝ X q (d 2)
  P Xt * Q Xz - P Xz * Q Xt

def actualMovingMarkAxialFactor (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (q : H) (i : Fin 4) : ℝ :=
  if i=0 then -actualMovingMarkP p X (d 3) q (fderiv ℝ X q (d 2)) / actualMovingMarkAxialDet p X d q
  else if i=2 then actualMovingMarkP p X (d 3) q (fderiv ℝ X q (d 0)) / actualMovingMarkAxialDet p X d q
  else 0

theorem original_moving_native_mark_has_literal_derivative
    (p : ChartParameters) (X W : H→MovingInput) (dy : H) (q : H)
    (hX : DifferentiableAt ℝ X q) (hW : DifferentiableAt ℝ W q)
    (hM : DifferentiableAt ℝ (movingActualMark p) (actualMovingMarkJet X dy q)) :
    HasDerivAt (fun t : ℝ=>movingActualMark p (actualMovingMarkJet (fun x=>X x+t • W x) dy q))
      (actualMovingMarkResponse p X W dy q) 0 := by
  let z := actualMovingMarkJet X dy q
  let v : MovingInput×MovingInput := (W q,fderiv ℝ W q dy)
  have E (t : ℝ) : actualMovingMarkJet (fun x=>X x+t • W x) dy q=z+t • v := by
    have D := (hX.hasFDerivAt.fun_add (hW.hasFDerivAt.const_smul t)).fderiv
    exact Prod.ext rfl (congrArg (fun L : H→L[ℝ]MovingInput=>L dy) D)
  have L : HasDerivAt (fun t : ℝ=>z+t • v) v 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add z)
  have D := hM.hasFDerivAt.comp_hasDerivAt_of_eq 0 L (by simp [z])
  have RHS : actualMovingMarkResponse p X W dy q = fderiv ℝ (movingActualMark p) z v := by
    change covectorS (movingActualMark p) z (W q) +
      covectorP (movingActualMark p) z (fderiv ℝ W q dy) = fderiv ℝ (movingActualMark p) z v
    have V : (W q,0)+(0,fderiv ℝ W q dy)=v := by simp [v]
    rw [←V,map_add]
    rfl
  simp only [E]
  rw [RHS]
  exact D

def actualMovingMarkAxialDisplacement (p : ChartParameters) (X : H→MovingInput)
    (d : Fin 4→H) (w : H→ℝ) (q : H) : MovingInput :=
  let a := actualMovingMarkAxialFactor p X d q
  (a 0 * w q) • fderiv ℝ X q (d 0) + (a 2 * w q) • fderiv ℝ X q (d 2)

theorem original_moving_native_axial_is_tangent
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (w : H→ℝ) (q : H) :
    actualMovingMarkAxialDisplacement p X d w q =
      fderiv ℝ X q (materialAxialVelocity d
        (fun x i=>actualMovingMarkAxialFactor p X d x i*w x) q) := by
  rw [materialAxialVelocity,map_sum]
  simp only [map_smul]
  unfold actualMovingMarkAxialDisplacement
  rw [Fin.sum_univ_four]
  have off (i : Fin 4) (h0 : i≠0) (h2 : i≠2) : actualMovingMarkAxialFactor p X d q i=0 := by
    simp [actualMovingMarkAxialFactor,h0,h2]
  rw [off 1 (by decide) (by decide),off 3 (by decide) (by decide)]
  simp

theorem original_moving_native_axial_solves_true_pq
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (w : H→ℝ) (q : H)
    (hn : actualMovingMarkAxialDet p X d q≠0) :
    let W := actualMovingMarkAxialDisplacement p X d w q
    actualMovingMarkP p X (d 3) q W=0 ∧ actualMovingMarkQ p X (d 3) q W=w q := by
  intro W
  unfold W actualMovingMarkAxialDisplacement
  simp only [actualMovingMarkAxialFactor,ite_true,show (2:Fin 4)≠0 by decide,ite_false,map_add,map_smul,smul_eq_mul]
  let P := actualMovingMarkP p X (d 3) q
  let Q := actualMovingMarkQ p X (d 3) q
  let xt := fderiv ℝ X q (d 0)
  let xz := fderiv ℝ X q (d 2)
  let A := P xt*Q xz-P xz*Q xt
  change A≠0 at hn
  change (-P xz/A*w q)*P xt+(P xt/A*w q)*P xz=0 ∧
    (-P xz/A*w q)*Q xt+(P xt/A*w q)*Q xz=w q
  constructor <;> field_simp [hn] <;> dsimp only [A] <;> ring

theorem original_moving_native_axial_mark_response
    (p : ChartParameters) (X : H→MovingInput) (d : Fin 4→H) (w : H→ℝ) (q : H)
    (rank : ∀ᶠ x in 𝓝 q,actualMovingMarkAxialDet p X d x≠0)
    (hP : DifferentiableAt ℝ (actualMovingMarkP p X (d 3)) q)
    (hW : DifferentiableAt ℝ (actualMovingMarkAxialDisplacement p X d w) q) :
    actualMovingMarkResponse p X (actualMovingMarkAxialDisplacement p X d w) (d 3) q=w q := by
  let P := actualMovingMarkP p X (d 3)
  let S := actualMovingMarkS p X (d 3)
  let W := actualMovingMarkAxialDisplacement p X d w
  let dy := d 3
  have hZ : (fun x=>P x (W x)) =ᶠ[𝓝 q] (fun _=>0) :=
    rank.mono (fun x hx=>(original_moving_native_axial_solves_true_pq p X d w x hx).1)
  have Z := congrArg (fun L : H→L[ℝ]ℝ=>L dy) hZ.fderiv_eq
  have D := congrArg (fun L : H→L[ℝ]ℝ=>L dy) (hP.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv
  have dZ : fderiv ℝ (fun x=>P x (W x)) q dy=0 := by simpa using Z
  have F : fderiv ℝ (fun x=>P x (W x)) q dy =
      fderiv ℝ P q dy (W q)+P q (fderiv ℝ W q dy) := by
    simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_comm] using D
  rw [F] at dZ
  have V := (original_moving_native_axial_solves_true_pq p X d w q rank.self_of_nhds).2
  change S q (W q)-fderiv ℝ P q dy (W q)=w q at V
  change S q (W q)+P q (fderiv ℝ W q dy)=w q
  linarith only [V,dZ]

#print axioms original_moving_native_mark_has_literal_derivative
#print axioms original_moving_native_axial_is_tangent
#print axioms original_moving_native_axial_solves_true_pq
#print axioms original_moving_native_axial_mark_response
end SAQG.Sections.Gravity.MaterialGramConnection
