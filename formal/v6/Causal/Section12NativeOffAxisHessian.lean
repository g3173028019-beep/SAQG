import Causal.Section12NativeSummedAction
import Causal.Section12NativeControls
import Causal.Section12LateralSchur
/-! Native fderiv, stationary pole elimination, and the geometry-only
coefficient of an off-axis segment of the registered source complex. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12 Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 650000

def lineK (b : ℝ) := middleMetricLinear (lineVel b) northAxis/√(lineA b)
def lineV (b : ℝ) := √referenceCellVolumeSquare/√(lineA b)
def srcPoleRow (d : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) (k : Fin 3) :=
  fderiv ℝ (actualPoleMap c a) d (chronControl .direct k)

theorem native_tilted_hessian_rows {x y h b : ℝ} (W : x<y) (A : 0<lineA b) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (Z : ∀ i, closedDefect (lateralLineRegistration x y h b) i=0)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    let d := lateralLineRegistration x y h b; let L := measuredStarL x y h b; let D := physD b x y
    let p := √(lineA b)*x; let q := √(lineA b)*y; let k := lineK b; let V := lineV b
    srcPoleRow d c a 0=poleUU h k p q L.E L.U L.V c V D ∧
    srcPoleRow d c a 1=poleU h k q L.E L.U L.V c V D ∧
    srcPoleRow d c a 2=poleV h k p L.E L.U L.V c V D := by
  let d := lateralLineRegistration x y h b; let L := measuredStarL x y h b;
  let D := physD b x y; let V := lineV b
  have J := native_three_control_jets (h:=h) W A
  have R (n : Fin 3) := actual_flat_pole_row_at_strict_lengths d (chronControl .direct n) C B Z c a
  have U := (actual_control_aggregate).1; have S := (actual_control_aggregate).2
  have sn := (Real.sqrt_pos.mpr A).ne'
  have ZV : √referenceCellVolumeSquare≠0 := (Real.sqrt_pos.mpr (by norm_num [referenceCellVolumeSquare])).ne'
  have M : V*D=(y-x)*√referenceCellVolumeSquare := by dsimp [V,D,lineV,physD];field_simp <;> ring
  have dD : D≠0 := (mul_pos (Real.sqrt_pos.mpr A) (sub_pos.mpr W)).ne'
  have Vn : V≠0 := div_ne_zero ZV sn
  have a₁ := actual_weighted_five_star_sum W A.ne' H C B _ _ _ _ J.1
  have a₂ := actual_weighted_five_star_sum W A.ne' H C B _ _ _ _ J.2.1
  have a₃ := actual_weighted_five_star_sum W A.ne' H C B _ _ _ _ J.2.2
  dsimp only at a₁ a₂ a₃ ⊢
  rw [native_actual_column_aggregates,native_actual_column_aggregates] at a₁
  rw [U,native_actual_column_aggregates] at a₂
  rw [S,native_actual_column_aggregates] at a₃
  have w (d' : ℝ) : 8*(y-x)*√referenceCellVolumeSquare=8*(V*D) := by rw [M];ring
  rw [w 0] at a₁ a₂ a₃
  unfold srcPoleRow
  rw [R 0,R 1,R 2,a₁,a₂,a₃]
  change _= -c*_/(8*V*D^3) ∧ _= -c*_/(8*V*D^2) ∧ _=c*_/(8*V*D^2)
  constructor
  · change c*(-(1/D^2)/(8*(V*D))*_)=_
    dsimp only [lineK];field_simp [dD,Vn] <;> ring
  constructor
  · change c*(-(1/D)/(8*(V*D))*_)=_
    dsimp only [lineK];field_simp [dD,Vn] <;> ring
  · change c*(-(-1/D)/(8*(V*D))*_)=_
    dsimp only [lineK];field_simp [dD,Vn] <;> ring

def srcTiltedMixed (d : NorthLengthVariation) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :=
  -srcPoleRow d c a 1*srcPoleRow d c a 2/srcPoleRow d c a 0

theorem native_tilted_schur {x y h b : ℝ} (hx : 0<x) (W : x<y) (A : 0<lineA b) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b))
    (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (Z : ∀ i, closedDefect (lateralLineRegistration x y h b) i=0)
    (c : ℝ) (a : RegisteredOpenHinge→ℝ) (hc : 0<c)
    (P : let L := measuredStarL x y h b;
      0<L.E ∧ 0<L.U ∧ 0<L.V ∧ L.E+h*L.U/(1-h)≠0 ∧ L.E-h*L.V/(1+h)≠0) :
    let d := lateralLineRegistration x y h b; let L := measuredStarL x y h b;
    -1/(x*y*srcTiltedMixed d c a) =
      (16*√referenceCellVolumeSquare/(9*c))*(y-x)/(x*y)*wedgeRate L.E L.U L.V h := by
  dsimp only at P ⊢
  have cV : 0<√referenceCellVolumeSquare := Real.sqrt_pos.mpr (by norm_num [referenceCellVolumeSquare])
  have V := div_pos cV (Real.sqrt_pos.mpr A)
  have R := native_tilted_hessian_rows W A H C B Z c a
  dsimp only at R
  unfold srcTiltedMixed
  rw [R.1,R.2.1,R.2.2]
  have F := angular_schur_interval (k:=lineK b) (sA:=√(lineA b)) H P.1 P.2.1 P.2.2.1 hc V (Real.sqrt_pos.mpr A) hx W P.2.2.2.1 P.2.2.2.2
  change -1/(x*y*mixedLateral _ _ _ _ _ _ _ _ _ _)=_
  dsimp only [lineV,physD]
  rw [F]
  have E : √(lineA b)*(√referenceCellVolumeSquare/√(lineA b))=√referenceCellVolumeSquare := by field_simp [(Real.sqrt_pos.mpr A).ne']
  rw [show 16*√(lineA b)*(√referenceCellVolumeSquare/√(lineA b))=16*√referenceCellVolumeSquare by rw [mul_assoc,E]]

#print axioms native_tilted_hessian_rows
#print axioms native_tilted_schur
end
end SAQG.Causal.FacetTransport
