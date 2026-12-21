import Gravity.PhysicalDevelopedPlane
import Gravity.ReggeDistribution

/-! Lorentzian index contraction for the true piecewise-constant
interpolant. On a shared spacelike facet, the scalar weak face trace
has no normal component; exactly the raised mixed jump remains.
Coordinates use the inverse of the actual tilted background metric. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 900000

def inverseBackground (i j : Fin 4) : ℝ :=
  (if i=j then 1 else 0)-(1001/85:ℝ)*tilt i*tilt j

theorem inverseBackground_symm (i j : Fin 4) : inverseBackground i j=inverseBackground j i := by
  simp only [inverseBackground,eq_comm (a:=j)]
  ring

theorem inverseBackground_raises (n : Coord) (i : Fin 4) :
    (∑ j : Fin 4, inverseBackground i j*flatPair n (axis j))=n i := by
  fin_cases i <;>
    norm_num [inverseBackground,Fin.sum_univ_succ,flatPair_apply,lorentz,d4,axis,tilt,Fin.succ]
      <;> ring

theorem axis_expansion_sum (x : Coord) : (∑ i : Fin 4,x i • axis i)=x :=
  refAxis_sum x

theorem map_axis_expansion (L : Coord →ₗ[ℝ] ℝ) (x : Coord) :
    (∑ i : Fin 4,x i*L (axis i))=L x := by
  calc
    _ = L (∑ i : Fin 4,x i • axis i) := by simp [map_sum,map_smul,smul_eq_mul]
    _ = L x := congrArg L (axis_expansion_sum x)

def flatDual (L : Coord →ₗ[ℝ] ℝ) : Coord :=
  fun i => ∑ j : Fin 4,inverseBackground i j*L (axis j)

theorem flatDual_pair (L : Coord →ₗ[ℝ] ℝ) (x : Coord) :
    flatPair (flatDual L) x=L x := by
  rw [flatPair_comm,←map_axis_expansion (flatPair x) (flatDual L)]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (inverseBackground i j*L (axis j))*flatPair x (axis i) := by
      simp only [flatDual,Finset.sum_mul]
    _ = ∑ j : Fin 4, ∑ i : Fin 4, (inverseBackground i j*L (axis j))*flatPair x (axis i) :=
      Finset.sum_comm
    _ = ∑ j : Fin 4, (∑ i : Fin 4, inverseBackground j i*flatPair x (axis i))*L (axis j) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [inverseBackground_symm i j]
      ring
    _ = L x := by simp only [inverseBackground_raises,map_axis_expansion]

theorem flatPair_nondegenerate_left (x : Coord) (h : ∀ y, flatPair x y=0) : x=0 := by
  funext i
  rw [←inverseBackground_raises x i]
  simp [h]

def AdjacentSpacelikeFacet.jumpBilin (A : AdjacentSpacelikeFacet) (p : Coord → EdgeMetric Coord) :
    LinearMap.BilinForm ℝ Coord :=
  interpBilinear A.future p-interpBilinear A.past p

theorem AdjacentSpacelikeFacet.jumpBilin_symmetric (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (x y : Coord) : A.jumpBilin p x y=A.jumpBilin p y x := by
  simp only [AdjacentSpacelikeFacet.jumpBilin,LinearMap.sub_apply]
  rw [interpBilinear_symm A.future p x y,interpBilinear_symm A.past p x y]

theorem AdjacentSpacelikeFacet.normal_split (A : AdjacentSpacelikeFacet) (x : Coord) :
    ∃ u : Ref 3, x=(-flatPair A.normal x) • A.normal+A.facet.tangent u := by
  obtain ⟨t,u,he⟩ := normal_tetrahedron_span A.facet A.normal A.normalUnit A.normalFacet x
  have h : -flatPair A.normal x=t := by
    have hn : flatPair A.normal A.normal= -1 := A.normalUnit
    rw [he,map_add,map_smul,hn]
    have hF : flatPair A.normal (A.facet.tangent u)=0 := A.normalFacet u
    rw [hF]
    simp
  exact ⟨u,by rw [h,←he]⟩

theorem AdjacentSpacelikeFacet.jumpBilin_decomposition (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (x y : Coord) :
    A.jumpBilin p x y =
      -(flatPair A.normal x*A.jumpForm p y) -
      flatPair A.normal y*A.jumpForm p x -
      flatPair A.normal x*flatPair A.normal y*A.jumpForm p A.normal := by
  let n := A.normal
  let U := A.jumpBilin p
  have h0 : U n=A.jumpForm p := rfl
  obtain ⟨u,hx⟩ := A.normal_split x
  obtain ⟨v,hy⟩ := A.normal_split y
  let X := flatPair n x
  let Y := flatPair n y
  have h1 : A.facet.tangent u=x+X • n := by
    change x=(-X) • n+A.facet.tangent u at hx
    rw [neg_smul] at hx
    calc
      _ = (-(X • n)+A.facet.tangent u)+X • n := by abel
      _ = _ := by rw [←hx]
  have h2 : A.facet.tangent v=y+Y • n := by
    change y=(-Y) • n+A.facet.tangent v at hy
    rw [neg_smul] at hy
    calc
      _ = (-(Y • n)+A.facet.tangent v)+Y • n := by abel
      _ = _ := by rw [←hy]
  have hc : U (A.facet.tangent u) (A.facet.tangent v)=0 :=
    sub_eq_zero.mpr (A.tangential_jump_zero p u v)
  rw [h1,h2] at hc
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hc
  rw [show U x n=U n x from A.jumpBilin_symmetric p x n,h0] at hc
  change U x y= -(X*A.jumpForm p y)-Y*A.jumpForm p x-X*Y*A.jumpForm p n
  linear_combination hc

def AdjacentSpacelikeFacet.traceJump (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, inverseBackground i j*A.jumpBilin p (axis i) (axis j)

theorem AdjacentSpacelikeFacet.trace_and_normal_cancel (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) : A.traceJump p= -(A.jumpForm p A.normal) := by
  let n := A.normal
  let c := fun i => flatPair n (axis i)
  let L := A.jumpForm p
  let z := L n
  change (∑ i : Fin 4, ∑ j : Fin 4, inverseBackground i j*A.jumpBilin p (axis i) (axis j))= -z
  simp_rw [A.jumpBilin_decomposition]
  change (∑ i : Fin 4, ∑ j : Fin 4, inverseBackground i j*(-(c i*L (axis j))-c j*L (axis i)-c i*c j*z))= -z
  have h1 : (∑ i : Fin 4, ∑ j : Fin 4, inverseBackground i j*(c i*L (axis j)))=z := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j : Fin 4, (∑ i : Fin 4, inverseBackground j i*c i)*L (axis j) := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [inverseBackground_symm i j]
        ring
      _ = z := by simp only [c,inverseBackground_raises,map_axis_expansion,z]
  have h2 : (∑ i : Fin 4, ∑ j : Fin 4, inverseBackground i j*(c j*L (axis i)))=z := by
    calc
      _ = ∑ i : Fin 4, (∑ j : Fin 4, inverseBackground i j*c j)*L (axis i) := by
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = z := by simp only [c,inverseBackground_raises,map_axis_expansion,z]
  have hnC : (∑ i : Fin 4,n i*c i)= -1 := by
    rw [show (∑ i : Fin 4,n i*c i)=flatPair n n by exact map_axis_expansion _ _]
    exact A.normalUnit
  have h3 : (∑ i : Fin 4, ∑ j : Fin 4, inverseBackground i j*(c i*c j*z))= -z := by
    calc
      _ = (∑ i : Fin 4, c i*(∑ j : Fin 4, inverseBackground i j*c j))*z := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = -z := by
        simp only [c,inverseBackground_raises]
        change (∑ i : Fin 4,c i*n i)*z=_
        have hcN : (∑ i : Fin 4,c i*n i)=(∑ i : Fin 4,n i*c i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hcN,hnC,neg_one_mul]
  simp only [mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,h1,h2,h3]
  ring

/-- The remaining vector after the Lorentz contraction really is tangent
to the facet, and is its proper Gram-raising of the actual jump. -/
theorem AdjacentSpacelikeFacet.restVector_is_raised (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) :
    flatDual (A.jumpForm p)+(A.jumpForm p A.normal) • A.normal=
      A.facet.tangent (A.raised p) := by
  let L := A.jumpForm p
  let z := L A.normal
  let v := A.facet.tangent (A.raised p)
  apply sub_eq_zero.mp
  apply flatPair_nondegenerate_left
  intro y
  simp only [map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,flatDual_pair,smul_eq_mul]
  change L y+z*flatPair A.normal y-flatPair v y=0
  obtain ⟨t,w,he⟩ := normal_tetrahedron_span A.facet A.normal A.normalUnit A.normalFacet y
  have hT : flatPair A.normal (A.facet.tangent w)=0 := A.normalFacet w
  have hV : flatPair v A.normal=0 := (flatPair_comm _ _).trans (A.normalFacet _)
  have hR : flatPair v (A.facet.tangent w)=L (A.facet.tangent w) := A.raised_pairing p w
  have hN : flatPair A.normal A.normal= -1 := A.normalUnit
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul,hT,hV,hR,hN,z]
  ring

theorem AdjacentSpacelikeFacet.rest_contracted_component (A : AdjacentSpacelikeFacet)
    (p : Coord → EdgeMetric Coord) (a : Fin 4) :
    (∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, weight inverseBackground a b i j *
      A.jumpBilin p (axis i) (axis j) * flatPair A.normal (axis b)) =
      (A.facet.tangent (A.raised p)) a := by
  let J := A.jumpBilin p
  let c := fun i : Fin 4 => flatPair A.normal (axis i)
  let L := A.jumpForm p
  let n := A.normal
  let G := inverseBackground
  change (∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, weight G a b i j*J (axis i) (axis j)*c b)=_
  have hp (i : Fin 4) : (∑ j : Fin 4, n j*J (axis i) (axis j))=L (axis i) := by
    rw [map_axis_expansion]
    exact A.jumpBilin_symmetric p _ _
  have hg (j : Fin 4) : (∑ b : Fin 4, G b j*c b)=n j := by
    calc
      _ = ∑ b : Fin 4, inverseBackground j b*flatPair n (axis b) := by
        apply Finset.sum_congr rfl
        intro b _
        exact congrArg (fun x : ℝ => x*c b) (inverseBackground_symm b j)
      _ = _ := inverseBackground_raises _ _
  have ha : (∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, G a i*G b j*J (axis i) (axis j)*c b)=
      flatDual L a := by
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4, G a i*G b j*J (axis i) (axis j)*c b := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ i : Fin 4, G a i*(∑ j : Fin 4, (∑ b : Fin 4, G b j*c b)*J (axis i) (axis j)) := by
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = flatDual L a := by simp only [hg,hp,flatDual,G]
  have hb : (∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, G a b*G i j*J (axis i) (axis j)*c b)=
      n a*A.traceJump p := by
    calc
      _ = ∑ b : Fin 4, (G a b*c b)*(∑ i : Fin 4, ∑ j : Fin 4, G i j*J (axis i) (axis j)) := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (∑ b : Fin 4, G a b*c b)*(∑ i : Fin 4, ∑ j : Fin 4, G i j*J (axis i) (axis j)) := by
        rw [Finset.sum_mul]
      _ = n a*A.traceJump p := by simp only [G,c,inverseBackground_raises,n,AdjacentSpacelikeFacet.traceJump,J]
  simp only [weight,sub_mul,Finset.sum_sub_distrib,ha,hb,A.trace_and_normal_cancel]
  have hvec := congrFun (A.restVector_is_raised p) a
  change flatDual L a+L n*n a=_ at hvec
  rw [←hvec]
  unfold L n
  ring

end
end SAQG.Sections.Gravity.ReggeInterpolation
