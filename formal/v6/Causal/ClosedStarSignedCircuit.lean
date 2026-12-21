import Causal.AmbientMiddleTurnLaw
import Causal.ActualAllHeightInterior

/-! Closed polar and equatorial star orientation data, from the same
marked shell. The intrinsic three-ray circuit law is recovered from
the determinant ordering rather than attributed to a Euclidean angle. -/
namespace SAQG.Causal
noncomputable section

theorem primitive_three_wedge_closed_circuit (x y z : ℝ×ℝ)
    (hx : 0<lorentzDot x x) (hy : 0<lorentzDot y y) (hz : 0<lorentzDot z z)
    (xy : orientedDet x y<0) (yz : orientedDet y z<0) (zx : orientedDet z x<0) :
    primitiveCanonicalTurn x y+primitiveCanonicalTurn y z+primitiveCanonicalTurn z x=0 := by
  rw [primitive_canonical_turn_neg_order x y hx hy xy,primitive_canonical_turn_neg_order y z hy hz yz,
    primitive_canonical_turn_neg_order z x hz hx zx]
  ring

end
end SAQG.Causal

namespace SAQG.Causal.FacetTransport
open Matrix
noncomputable section
set_option maxHeartbeats 250000

theorem actual_closed_polar_oriented_shell_circuit (b : Bool) :
    let c := starPole b
    let u := northEquator 0
    let v := northEquator 1
    let w := northEquator 2
    (middleShellOrientedVolume c u v)^2=1 ∧
      middleShellOrientedVolume c v w=middleShellOrientedVolume c u v ∧
      middleShellOrientedVolume c w u=middleShellOrientedVolume c u v := by
  cases b <;> norm_num [middleShellOrientedVolume,starPole,northEquator,
    actualShellVector,obliqueReferencePoint,Matrix.det_fin_three]

theorem actual_closed_equator_oriented_shell_circuit (h : Fin 3) :
    let c := northEquator h
    let x := otherEquator h true
    let y := otherEquator h false
    let a := starPole false
    let b := starPole true
    let k := middleShellOrientedVolume c x a
    k^2=1 ∧ middleShellOrientedVolume c x b= -k ∧
      middleShellOrientedVolume c y a= -k ∧ middleShellOrientedVolume c y b=k := by
  fin_cases h <;> norm_num [middleShellOrientedVolume,starPole,northEquator,otherEquator,
    actualShellVector,obliqueReferencePoint,Matrix.det_fin_three]

private theorem det_scale_neg {q k R m : ℝ} (K : 0<k^2) (P : 0<R) (H : 0<k*m)
    (E : q*k^2= -R*(k*m)) : q<0 :=
  neg_of_mul_neg_left (E.symm ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr P) H) K.le

private theorem closed_three_turns_through_readback {A : Type*} (P D : A→A→ℝ) (N : A→ℝ×ℝ)
    (x y z : A) (k R : ℝ) (K0 : k≠0) (R0 : 0<R)
    (X : 0<P x x) (Y : 0<P y y) (Z : 0<P z z)
    (Dxy : D x y=k) (DY : 0<k*D y z) (DZ : 0<k*D z x)
    (F : ∀ r s, orientedDet (N r) (N s)*k^2=(-R)*(k*D r s))
    (M : ∀ r s, lorentzDot (N r) (N s)=P r s) :
    canonicalGramTurn (P x x) (P y y) (P x y)+
      canonicalGramTurn (P y y) (P z z) (P y z)+canonicalGramTurn (P z z) (P x x) (P z x)=0 := by
  have K2 : 0<k^2 := sq_pos_of_ne_zero K0
  have S : 0<k*D x y := by rw [Dxy,← pow_two]; exact K2
  have I := primitive_three_wedge_closed_circuit (N x) (N y) (N z)
    ((M x x).symm ▸ X) ((M y y).symm ▸ Y) ((M z z).symm ▸ Z)
    (det_scale_neg K2 R0 S (F x y)) (det_scale_neg K2 R0 DY (F y z))
    (det_scale_neg K2 R0 DZ (F z x))
  simpa only [primitiveCanonicalTurn,M] using I

theorem ambient_closed_three_turns_cancel (a b x y z : FlatWardVector)
    (T : middleTangentGram a b≠0)
    (X : 0<middleProjectedGram a b x x) (Y : 0<middleProjectedGram a b y y)
    (Z : 0<middleProjectedGram a b z z) (G : 0<middleProjectedGap a b x y)
    (M₁ : 0<(middleAmbientFrame a b x y).det*(middleAmbientFrame a b y z).det)
    (M₂ : 0<(middleAmbientFrame a b x y).det*(middleAmbientFrame a b z x).det) :
    middleAmbientTurn a b x y+middleAmbientTurn a b y z+middleAmbientTurn a b z x=0 := by
  let D : FlatWardVector→FlatWardVector→ℝ := fun r s => (middleAmbientFrame a b r s).det
  let k := D x y
  let R := √(middleProjectedGap a b x y)
  let N := middleNormalCoords a b x y
  have DY : 0<k*D y z := M₁
  have DZ : 0<k*D z x := M₂
  have K0 : k≠0 := by
    intro H
    simp only [H,zero_mul,lt_irrefl] at DY
  have R0 : 0<R := Real.sqrt_pos.2 G
  have E (r s : FlatWardVector) : orientedDet (N r) (N s)*k^2 = -R*(k*D r s) := by
    have H : orientedDet (N r) (N s)*k= -R*D r s := middle_normal_coords_oriented_det a b x y r s K0 X
    calc
      _ = (orientedDet (N r) (N s)*k)*k := by rw [pow_two k,mul_assoc]
      _ = (-R*D r s)*k := congrArg (·*k) H
      _ = _ := by ac_rfl
  have J (r s : FlatWardVector) : lorentzDot (N r) (N s)=middleProjectedGram a b r s :=
    middle_normal_coords_metric a b x y r s K0 T X G
  simpa only [middleAmbientTurn] using closed_three_turns_through_readback
    (fun r s => middleProjectedGram a b r s) D N x y z k R K0 R0 X Y Z rfl DY DZ E J

#print axioms actual_closed_polar_oriented_shell_circuit
#print axioms actual_closed_equator_oriented_shell_circuit
#print axioms ambient_closed_three_turns_cancel
end
end SAQG.Causal.FacetTransport
