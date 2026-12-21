import Causal.Section12NativeDyadAction
import Causal.Section12NativeEquatorialSum
/-! The sum over the five physical hinges of the true open action. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 650000
def lineLength (x y h b : ℝ) (i : Link) :=
  let p := lateralPoint x y (h+b*x) (h+b*y)
  middleMetricLinear (p (.shell i)-p .old) (p (.shell i)-p .new)

theorem num_is_measured_line (x y h b : ℝ) (i : ClosedHingeIndex) :
     lateralAreaNum (lateralLineRegistration x y h b) i = 2*lineLength x y h b (closedLink i) := by
  unfold lateralAreaNum lateralLineRegistration lineLength
  simp only [actual_lateral_length_read]
  let p := lateralPoint x y (h+b*x) (h+b*y)
  let u := p (.shell (closedLink i))-p .old; let v := p (.shell (closedLink i))-p .new
  have dif : p .old-p .new=v-u := by dsimp [v,u];abel
  change middleMetricLinear (p .old-p (.shell _)) (p .old-p (.shell _))+
    middleMetricLinear (p .new-p (.shell _)) (p .new-p (.shell _))-
    middleMetricLinear (p .old-p .new) (p .old-p .new)=2*middleMetricLinear u v
  rw [←neg_sub (p (.shell (closedLink i))) (p .old),←neg_sub (p (.shell (closedLink i))) (p .new),dif]
  change middleMetricLinear (-u) (-u)+middleMetricLinear (-v) (-v)-middleMetricLinear (v-u) (v-u)=_
  simp only [map_neg,LinearMap.neg_apply,neg_neg,map_sub,LinearMap.sub_apply]
  rw [middle_metric_symm u v];ring

def poleAcoef (p : Bool) (h : ℝ) (r : LinkData ℝ) :=
  equatorSum r+3*h*r (starPole p)/poleFactor p h
def dPolar (p : Bool) (h : ℝ) : ℝ := if p then 1+h else 1-h

private theorem actual_weighted_polar_star {x y h b : ℝ} (W : x<y) (A : lineA b≠0) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s)
    (p : Bool) :
    let d := lateralLineRegistration x y h b
    closedAreaPole d (.inl p)*closedDefectSlope d v (.inl p) =
      (-l/(8*(y-x)*√referenceCellVolumeSquare))*(lineLength x y h b (starPole p)/dPolar p h)*
      poleAcoef p h r*poleAcoef p h s := by
  let d := lateralLineRegistration x y h b; let T := latDyadBracket d r s (starPole p)
  have Y (k : Fin 3) : 1-lateralCellSign (!p,k)*h=dPolar p h := by cases p <;> simp [dPolar,lateralCellSign]
  have F (k : Fin 3) := pole_wedge_from_native_dyad W A H C B v l r s J p k
  dsimp only at F
  have Z (k : Fin 3) : closedAreaPole d (.inl p)*polarAngleSlope d v p k=
      (-2*lineLength x y h b (starPole p)/(8*(y-x)*dPolar p h*√referenceCellVolumeSquare))*
      (l*T (polarIn k) (polarOut k)) := by simpa only [num_is_measured_line,closedLink,neg_mul,Y,d,T] using F k
  dsimp only
  change closedAreaPole d (.inl p)*(polarAngleSlope d v p 0+polarAngleSlope d v p 1+polarAngleSlope d v p 2)=_
  rw [mul_add,mul_add,Z,Z,Z]
  have K := actual_three_dyad_brackets W A C H p r s
  change T .E₁ .E₂+T .E₁ .E₃+T .E₂ .E₃=poleAcoef p h r*poleAcoef p h s/2 at K
  have Sym : T .E₃ .E₁=T .E₁ .E₃ := by
    let G:=registeredStarGram d (starPole p)
    have a := (C.2 p).1.ne'
    have S : G .E₃ .E₁=G .E₁ .E₃ := by dsimp [G,d];rw [native_tilted_second_gram W A _ _ _ a,native_tilted_second_gram W A _ _ _ a,middle_metric_symm]
    dsimp [T,latDyadBracket];unfold wedgeBracket
    dsimp only [G] at S
    rw [S];ring
  let g := -2*lineLength x y h b (starPole p)/(8*(y-x)*dPolar p h*√referenceCellVolumeSquare)
  change g*(l*T .E₂ .E₃)+g*(l*T .E₃ .E₁)+g*(l*T .E₁ .E₂)=_
  rw [Sym,show g*(l*T .E₂ .E₃)+g*(l*T .E₁ .E₃)+g*(l*T .E₁ .E₂)=g*l*(T .E₁ .E₂+T .E₁ .E₃+T .E₂ .E₃) by ring,K]
  dsimp [g];simp only [div_eq_mul_inv,mul_inv_rev];ring

private theorem actual_weighted_equatorial_star {x y h b : ℝ} (W : x<y) (A : lineA b≠0) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s)
    (k : Fin 3) :
    let d := lateralLineRegistration x y h b
    closedAreaPole d (.inr k)*closedDefectSlope d v (.inr k)=
      (-l/(8*(y-x)*√referenceCellVolumeSquare))*lineLength x y h b (northEquator k)*
      equatorialCoeff h (aggregated r) (aggregated s) := by
  let d := lateralLineRegistration x y h b
  let T := latDyadBracket d r s (northEquator k)
  let g := -2*lineLength x y h b (northEquator k)/(8*(y-x)*√referenceCellVolumeSquare)
  have Y (a p : Bool) : 1-lateralCellSign (equatorialStarCell k a p)*h=dPolar p h := by
    cases p <;> simp [dPolar,lateralCellSign,equatorialStarCell]
  have Z (a p : Bool) : closedAreaPole d (.inr k)*eqAngleSlope d v k a p=
      (g*l)*(T (otherEquator k a) (starPole p)/dPolar p h) := by
    rw [eq_wedge_from_native_dyad W A H C B v l r s J k a p,num_is_measured_line,Y]
    dsimp [g,T,d,closedLink];simp only [div_eq_mul_inv,mul_inv_rev];ring
  dsimp only
  change closedAreaPole d (.inr k)*((eqAngleSlope d v k false false+eqAngleSlope d v k false true)+
    (eqAngleSlope d v k true false+eqAngleSlope d v k true true))=_
  rw [mul_add,mul_add,mul_add,Z,Z,Z,Z]
  simp only [←mul_add]
  have Q := actual_four_dyad_brackets W A C H k r s
  change (T (otherEquator k true) .U/(1-h)+T (otherEquator k true) .V/(1+h))+
      (T (otherEquator k false) .U/(1-h)+T (otherEquator k false) .V/(1+h))=_ at Q
  rw [add_comm _ (_+_)]
  change g*l*((T (otherEquator k true) .U/(1-h)+T (otherEquator k true) .V/(1+h))+
    (T (otherEquator k false) .U/(1-h)+T (otherEquator k false) .V/(1+h)))=_
  rw [Q];dsimp [g];ring

def measuredStarL (x y h b : ℝ) : StarColumn :=
  ⟨equatorSum (lineLength x y h b)/3,lineLength x y h b .U,lineLength x y h b .V⟩

theorem actual_weighted_five_star_sum {x y h b : ℝ} (W : x<y) (A : lineA b≠0) (H : |h|<1)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (B : ExteriorBranchAt (lateralLineRegistration x y h b))
    (v : NorthLengthVariation) (l : ℝ) (r s : LinkData ℝ) (J : PoleJet (lateralLineRegistration x y h b) v l r s) :
    let d := lateralLineRegistration x y h b; let L := measuredStarL x y h b
    (∑ i : ClosedHingeIndex, closedAreaPole d i*closedDefectSlope d v i)=
      -l/(8*(y-x)*√referenceCellVolumeSquare)*sumLengthAngles h L.E L.U L.V (aggregated r) (aggregated s) := by
  dsimp only
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fin.sum_univ_three]
  simp only [actual_weighted_polar_star W A H C B v l r s J,actual_weighted_equatorial_star W A H C B v l r s J]
  dsimp [sumLengthAngles,measuredStarL,aggregated,poleAcoef,dPolar,starPole,poleFactor,covMinus,covPlus,equatorSum,northEquator]
  simp only [div_neg,inv_neg,mul_neg,neg_mul]
  ring

#print axioms num_is_measured_line
#print axioms actual_weighted_five_star_sum
end
end SAQG.Causal.FacetTransport
