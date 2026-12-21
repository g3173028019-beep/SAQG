import Gravity.ReggeIntrinsicLengthJet

/-! All actual wedge angles for any fixed admissible constant metric
read relative to one explicitly constructed oriented Lorentz normal
frame. The signed cyclic angles vanish, without requiring the constant
metric to equal the originally registered tilted background. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 900000

def normalMetricPair (A B C : ℝ) (u v : NVec ℝ) : ℝ :=
  A*u.time*v.time+B*(u.time*v.axis+u.axis*v.time)+C*u.axis*v.axis

def normalReframe (A B C : ℝ) (u : NVec ℝ) : NVec ℝ :=
  ⟨Real.sqrt (-A)*(u.time+B/A*u.axis),Real.sqrt (C-B^2/A)*u.axis⟩

theorem normalReframe_pair (A B C : ℝ) (hA : A<0) (hC : 0<C-B^2/A)
    (u v : NVec ℝ) :
    eta (normalReframe A B C u) (normalReframe A B C v)=normalMetricPair A B C u v := by
  have h₁ : Real.sqrt (-A)*Real.sqrt (-A)=-A := Real.mul_self_sqrt (by linarith)
  have h₂ : Real.sqrt (C-B^2/A)*Real.sqrt (C-B^2/A)=C-B^2/A := Real.mul_self_sqrt hC.le
  calc
    _=-(Real.sqrt (-A)*Real.sqrt (-A))*(u.time+B/A*u.axis)*(v.time+B/A*v.axis)+
        (Real.sqrt (C-B^2/A)*Real.sqrt (C-B^2/A))*u.axis*v.axis := by
      simp only [eta,normalReframe]
      ring
    _=_ := by
      rw [h₁,h₂]
      unfold normalMetricPair
      field_simp [hA.ne]
      ring

theorem normalReframe_orientedArea (A B C : ℝ) (u v : NVec ℝ) :
    SignedGramAngle.orientedArea (normalReframe A B C u) (normalReframe A B C v)=
      (Real.sqrt (-A)*Real.sqrt (C-B^2/A))*SignedGramAngle.orientedArea u v := by
  unfold SignedGramAngle.orientedArea normalReframe
  dsimp only
  ring

theorem common_normal_metric_angle_sum_zero {I : Type} [Fintype I]
    (next : Equiv.Perm I) (pos : I→Bool) (v : I→NVec ℝ) (A B C : ℝ)
    (hA : A<0) (hC : 0<C-B^2/A)
    (hsp : ∀ i,0<normalMetricPair A B C (v i) (v i))
    (hs : ∀ i,if pos i then 0≤SignedGramAngle.orientedArea (v i) (v (next i))
      else SignedGramAngle.orientedArea (v i) (v (next i))≤0) :
    (∑ i : I,SignedGramAngle.signedAngle (pos i) (normalMetricPair A B C (v i) (v i))
      (normalMetricPair A B C (v (next i)) (v (next i)))
      (normalMetricPair A B C (v i) (v (next i))))=0 := by
  let w := fun i => normalReframe A B C (v i)
  have hκ : 0≤Real.sqrt (-A)*Real.sqrt (C-B^2/A) := by positivity
  have h (i : I) :
      SignedGramAngle.signedAngle (pos i) (normalMetricPair A B C (v i) (v i))
        (normalMetricPair A B C (v (next i)) (v (next i))) (normalMetricPair A B C (v i) (v (next i))) =
      SignedGramAngle.rayRapidity (w (next i))-SignedGramAngle.rayRapidity (w i) := by
    simp only [←normalReframe_pair A B C hA hC]
    apply SignedGramAngle.signed_angle_difference
    · exact (normalReframe_pair A B C hA hC _ _).symm ▸ hsp i
    · exact (normalReframe_pair A B C hA hC _ _).symm ▸ hsp (next i)
    · rw [normalReframe_orientedArea]
      have hi := hs i
      cases he : pos i
      · simp only [he,Bool.false_eq_true,if_false] at hi ⊢
        exact mul_nonpos_of_nonneg_of_nonpos hκ hi
      · simp only [he,if_true] at hi ⊢
        exact mul_nonneg hκ hi
  simp only [h,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp next (fun i => SignedGramAngle.rayRapidity (w i)),sub_self]

def AffineCell.constantSquaredEdge (S : AffineCell) (G : LinearMap.BilinForm ℝ Coord) (i j : Vtx) : ℝ :=
  G (S.vertex j-S.vertex i) (S.vertex j-S.vertex i)

theorem metricFromSquaredEdges_constant (S : AffineCell) (h : 0<S.h)
    (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x) (u v : Coord) :
    metricFromSquaredEdges S (S.constantSquaredEdge G) u v=G u v := by
  let e := fun k : Fin 4 => S.physicalLinear (refAxis k)
  let coord := S.directionCoeffs
  have hside (i j : Fin 4) : S.vertex (some j)-S.vertex (some i)=e j-e i := by
    change _=S.physicalLinear (refAxis j)-S.physicalLinear (refAxis i)
    rw [←S.physical_spoke,←S.physical_spoke]
    abel
  have hpol (i j : Fin 4) :
      (S.constantSquaredEdge G none (some i)+S.constantSquaredEdge G none (some j)-
        S.constantSquaredEdge G (some i) (some j))/2=G (e i) (e j) := by
    unfold AffineCell.constantSquaredEdge
    rw [hside,S.physical_spoke,S.physical_spoke]
    change (G (e i) (e i)+G (e j) (e j)-G (e j-e i) (e j-e i))/2=_
    simp only [map_sub,LinearMap.sub_apply]
    rw [hG (e j) (e i)]
    ring
  unfold metricFromSquaredEdges
  simp_rw [hpol]
  have he (x : Coord) : (∑ i : Fin 4, coord x i • e i)=x := S.direction_expansion h x
  calc
    _=G (∑ i : Fin 4,coord u i • e i) (∑ j : Fin 4,coord v j • e j) := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=_ := by rw [he,he]

def PhysicalNormalPlane.constantSchur (P : PhysicalNormalPlane) (G : LinearMap.BilinForm ℝ Coord)
    (u v : NVec ℝ) : ℝ :=
  let x := P.triangle.tangent (refAxis 0)
  let y := P.triangle.tangent (refAxis 1)
  scalarSchur (G x x) (G x y) (G y y) (G x (P.physical u)) (G y (P.physical u))
    (G x (P.physical v)) (G y (P.physical v)) (G (P.physical u) (P.physical v))

theorem PhysicalNormalPlane.actualConstantSchur (P : PhysicalNormalPlane) (S : AffineCell)
    (h : 0<S.h) (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x)
    (u v : NVec ℝ) :
    P.actualEdgeSchur S (S.constantSquaredEdge G) u v=P.constantSchur G u v := by
  simp only [PhysicalNormalPlane.actualEdgeSchur,PhysicalNormalPlane.constantSchur,
    metricFromSquaredEdges_constant S h G hG]

theorem PhysicalNormalPlane.constantSchur_normalMetricPair (P : PhysicalNormalPlane)
    (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x) (u v : NVec ℝ) :
    P.constantSchur G u v=normalMetricPair (P.constantSchur G ⟨1,0⟩ ⟨1,0⟩)
      (P.constantSchur G ⟨1,0⟩ ⟨0,1⟩) (P.constantSchur G ⟨0,1⟩ ⟨0,1⟩) u v := by
  unfold PhysicalNormalPlane.constantSchur PhysicalNormalPlane.physical normalMetricPair scalarSchur
  dsimp only
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [hG P.m P.n]
  ring

theorem indexed_constant_metric_length_wedges_zero {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (pos : I→Bool)
    (G : LinearMap.BilinForm ℝ Coord) (hG : ∀ x y,G x y=G y x)
    (hA : P.constantSchur G ⟨1,0⟩ ⟨1,0⟩<0)
    (hC : 0<P.constantSchur G ⟨0,1⟩ ⟨0,1⟩ -
      (P.constantSchur G ⟨1,0⟩ ⟨0,1⟩)^2/P.constantSchur G ⟨1,0⟩ ⟨1,0⟩)
    (hsp : ∀ i,0<P.constantSchur G (X i).ray (X i).ray)
    (hs : ∀ i,if pos i then 0≤SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray≤0) :
    (∑ i : I,P.actualEdgeWedge (X i).after ((X i).after.constantSquaredEdge G)
      (pos i) (X i).ray (X (next i)).ray)=0 := by
  let A := P.constantSchur G ⟨1,0⟩ ⟨1,0⟩
  let B := P.constantSchur G ⟨1,0⟩ ⟨0,1⟩
  let C := P.constantSchur G ⟨0,1⟩ ⟨0,1⟩
  have hRead (i : I) (u v : NVec ℝ) :
      P.actualEdgeSchur (X i).after ((X i).after.constantSquaredEdge G) u v=normalMetricPair A B C u v :=
    (P.actualConstantSchur _ (X i).after_size G hG u v).trans (P.constantSchur_normalMetricPair G hG u v)
  have hsp' (i : I) : 0<normalMetricPair A B C (X i).ray (X i).ray :=
    (P.constantSchur_normalMetricPair G hG _ _) ▸ hsp i
  simp only [PhysicalNormalPlane.actualEdgeWedge,hRead]
  exact common_normal_metric_angle_sum_zero next pos (fun i => (X i).ray) A B C hA hC hsp' hs

end
end SAQG.Sections.Gravity.ReggeInterpolation
