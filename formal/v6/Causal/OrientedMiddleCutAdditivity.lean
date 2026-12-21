import Causal.CanonicalBoundaryTurn

/-! A real, oriented normal-planar proof of the four-wedge middle
hinge identity: two caps have opposite tip rays and contain the same
two remaining shell rays. The primitive requirements are strict
spacelikeness and the geometric determinant signs, not an assumed
angle sum. The four rays need not be pairwise antipodal. -/
namespace SAQG.Causal
noncomputable section
set_option maxHeartbeats 250000

def primitiveRayLength (x : ℝ×ℝ) : ℝ := √(lorentzDot x x)
def primitiveRaySector (x : ℝ×ℝ) : ℝ := if x.2<0 then -1 else 1
def primitiveRayRapidity (x : ℝ×ℝ) : ℝ :=
  Real.arsinh (x.1/(primitiveRayLength x*primitiveRaySector x))

theorem primitive_ray_sector_sq (x : ℝ×ℝ) : (primitiveRaySector x)^2=1 := by
  unfold primitiveRaySector
  split <;> norm_num

theorem primitive_spacelike_ray_coordinates (x : ℝ×ℝ) (hx : 0<lorentzDot x x) :
    spacelikeRay (primitiveRayLength x) (primitiveRaySector x) (primitiveRayRapidity x)=x := by
  let R := primitiveRayLength x
  let S := primitiveRaySector x
  let Y := primitiveRayRapidity x
  have rp : 0<R := Real.sqrt_pos.2 hx
  have rs : R^2=lorentzDot x x := Real.sq_sqrt hx.le
  have ss : S^2=1 := primitive_ray_sector_sq x
  have sn : S≠0 := by intro e; rw [e] at ss; norm_num at ss
  have A : R*S*Real.sinh Y=x.1 := by
    unfold Y primitiveRayRapidity
    change R*S*Real.sinh (Real.arsinh (x.1/(R*S)))=x.1
    rw [Real.sinh_arsinh,mul_div_cancel₀ _ (mul_ne_zero rp.ne' sn)]
  have B : (R*Real.cosh Y)^2=x.2^2 := by
    have hs := Real.cosh_sq_sub_sinh_sq Y
    have H : (R*Real.sinh Y)^2=x.1^2 := by
      have H' := congrArg (fun t : ℝ => t^2) A
      calc
        _ = (R*S*Real.sinh Y)^2 := by
          rw [show (R*S*Real.sinh Y)^2 = (R*Real.sinh Y)^2*S^2 by ring,ss,mul_one]
        _ = _ := H'
    unfold lorentzDot at rs
    calc
      _ = R^2*((Real.cosh Y)^2-(Real.sinh Y)^2)+(R*Real.sinh Y)^2 := by ring
      _ = _ := by rw [hs,mul_one,H]; nlinarith
  have C : R*Real.cosh Y=|x.2| := by
    have hp : 0≤R*Real.cosh Y := (mul_pos rp (Real.cosh_pos _)).le
    have H := congrArg Real.sqrt B
    rwa [Real.sqrt_sq hp,Real.sqrt_sq_eq_abs] at H
  have D : S*|x.2|=x.2 := by
    unfold S primitiveRaySector
    split
    · rename_i H
      rw [abs_of_neg H,neg_mul,one_mul,neg_neg]
    · rename_i H
      rw [abs_of_nonneg (le_of_not_gt H),one_mul]
  exact Prod.ext A (show R*S*Real.cosh Y=x.2 by
    calc
      _ = S*(R*Real.cosh Y) := by ring
      _ = _ := by rw [C,D])

def primitiveCanonicalTurn (x y : ℝ×ℝ) : ℝ :=
  canonicalGramTurn (lorentzDot x x) (lorentzDot y y) (lorentzDot x y)

theorem primitive_canonical_turn_pos_order (x y : ℝ×ℝ)
    (hx : 0<lorentzDot x x) (hy : 0<lorentzDot y y) (H : 0<orientedDet x y) :
    primitiveCanonicalTurn x y=primitiveRayRapidity y-primitiveRayRapidity x := by
  have D := canonical_turn_from_positive_circuit (primitiveRayRapidity x)
    (primitiveRayRapidity y) (primitiveRayLength x) (primitiveRayLength y)
    (primitiveRaySector x) (primitiveRaySector y)
    (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy) (primitive_ray_sector_sq x)
    (primitive_ray_sector_sq y)
  rw [primitive_spacelike_ray_coordinates x hx,primitive_spacelike_ray_coordinates y hy] at D
  exact D H

theorem primitive_canonical_turn_swap (x y : ℝ×ℝ) :
    primitiveCanonicalTurn x y=primitiveCanonicalTurn y x := by
  have E : lorentzDot x y=lorentzDot y x := by unfold lorentzDot; ring
  conv_rhs => unfold primitiveCanonicalTurn; rw [← E]
  simp only [primitiveCanonicalTurn,canonicalGramTurn,GramSignedTurn,mul_comm (lorentzDot x x),
    mul_comm (√(lorentzDot x x))]

theorem primitive_canonical_turn_neg_order (x y : ℝ×ℝ)
    (hx : 0<lorentzDot x x) (hy : 0<lorentzDot y y) (H : orientedDet x y<0) :
    primitiveCanonicalTurn x y=primitiveRayRapidity x-primitiveRayRapidity y := by
  rw [primitive_canonical_turn_swap x y]
  apply primitive_canonical_turn_pos_order y x hy hx
  have E : orientedDet y x=-(orientedDet x y) := by unfold orientedDet; ring
  rw [E]
  exact neg_pos.mpr H

theorem primitive_four_wedge_boundary_cancellation (x y a b : ℝ×ℝ)
    (hx : 0<lorentzDot x x) (hy : 0<lorentzDot y y)
    (ha : 0<lorentzDot a a) (hb : 0<lorentzDot b b)
    (xa : orientedDet x a<0) (xb : 0<orientedDet x b)
    (ya : 0<orientedDet y a) (yb : orientedDet y b<0) :
    primitiveCanonicalTurn x a+primitiveCanonicalTurn x b+
      (primitiveCanonicalTurn y a+primitiveCanonicalTurn y b)=0 := by
  rw [primitive_canonical_turn_neg_order x a hx ha xa,
    primitive_canonical_turn_pos_order x b hx hb xb,
    primitive_canonical_turn_pos_order y a hy ha ya,
    primitive_canonical_turn_neg_order y b hy hb yb]
  ring

theorem primitive_four_wedge_boundary_with_anchors (x y a b : ℝ×ℝ) (u v : ℝ)
    (hx : 0<lorentzDot x x) (hy : 0<lorentzDot y y)
    (ha : 0<lorentzDot a a) (hb : 0<lorentzDot b b)
    (xa : orientedDet x a<0) (xb : 0<orientedDet x b)
    (ya : 0<orientedDet y a) (yb : orientedDet y b<0) :
    (u+(primitiveCanonicalTurn x a+primitiveCanonicalTurn x b))+
      (v+(primitiveCanonicalTurn y a+primitiveCanonicalTurn y b))=u+v := by
  linear_combination primitive_four_wedge_boundary_cancellation x y a b hx hy ha hb xa xb ya yb

#print axioms primitive_spacelike_ray_coordinates
#print axioms primitive_four_wedge_boundary_cancellation
#print axioms primitive_four_wedge_boundary_with_anchors
end
end SAQG.Causal
