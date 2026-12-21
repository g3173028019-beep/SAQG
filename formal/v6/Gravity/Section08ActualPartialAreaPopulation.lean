import Gravity.Section08ActualPartialGramPopulation
import Gravity.Section08ActualRetainedPhysicalRemainder

/-! Uniform proper area and area variation on the very same recharted
hinge, using its genuine physical squared sides and frozen flat Gram.
The final error is linked to normalized original geodesic lengths. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set AffineStar SimplexStokes RegisteredHingeArea
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3200000

theorem areaFromSquaredSides_gram_Lipschitz (u v : Fin 3→ℝ) (C : ℝ) (hC : 0≤C)
    (hu : ‖u‖≤C) (hv : ‖v‖≤C) :
    |gramDet u-gramDet v|≤(13/2:ℝ)*C*‖u-v‖ := by
  have U (i : Fin 3) : |u i|≤C := (by rw [←Real.norm_eq_abs]; exact (norm_le_pi_norm u i).trans hu)
  have V (i : Fin 3) : |v i|≤C := (by rw [←Real.norm_eq_abs]; exact (norm_le_pi_norm v i).trans hv)
  have W (i : Fin 3) : |u i-v i|≤‖u-v‖ := by rw [←Real.norm_eq_abs]; exact norm_le_pi_norm (u-v) i
  have A : |u 0*u 1-v 0*v 1|≤2*C*‖u-v‖ := by
    rw [show u 0*u 1-v 0*v 1=(u 0-v 0)*u 1+v 0*(u 1-v 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (W 0) (U 1) (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul (V 0) (W 1) (abs_nonneg _) hC)).trans_eq (by ring)
  let x := (u 0+u 1-u 2)/2
  let y := (v 0+v 1-v 2)/2
  have abs3 (x y z : ℝ) : |(x+y-z)/2|≤(|x|+|y|+|z|)/2 := by
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (by norm_num)
  have X : |x|≤(3/2:ℝ)*C := (abs3 _ _ _).trans (by linarith [U 0,U 1,U 2])
  have Y : |y|≤(3/2:ℝ)*C := (abs3 _ _ _).trans (by linarith [V 0,V 1,V 2])
  have Z : |x-y|≤(3/2:ℝ)*‖u-v‖ := by
    rw [show x-y=((u 0-v 0)+(u 1-v 1)-(u 2-v 2))/2 by unfold x y; ring]
    exact (abs3 _ _ _).trans (by linarith [W 0,W 1,W 2])
  have B : |x^2-y^2|≤(9/2:ℝ)*C*‖u-v‖ := by
    rw [show x^2-y^2=(x-y)*(x+y) by ring,abs_mul]
    have W : |x+y|≤3*C := (abs_add_le _ _).trans (by linarith only [X,Y])
    exact (mul_le_mul Z W (abs_nonneg _) (by positivity)).trans_eq (by ring)
  change |u 0*u 1-x^2-(v 0*v 1-y^2)|≤_
  rw [show u 0*u 1-x^2-(v 0*v 1-y^2)=(u 0*u 1-v 0*v 1)-(x^2-y^2) by abel]
  exact ((abs_sub _ _).trans (add_le_add A B)).trans_eq (by ring)

theorem actual_triangleArea_Lipschitz_from_flat_Gram (u v : Fin 3→ℝ) (C μ : ℝ)
    (hC : 0≤C) (hμ : 0<μ) (hu : ‖u‖≤C) (hv : ‖v‖≤C) (hvGram : μ≤gramDet v) :
    |triangleArea u-triangleArea v|≤((13/4:ℝ)*C/Real.sqrt μ)*‖u-v‖ := by
  let x := gramDet u
  let y := gramDet v
  let s := Real.sqrt x
  let t := Real.sqrt y
  have ty : 0<t := Real.sqrt_pos.mpr (hμ.trans_le hvGram)
  have tm : Real.sqrt μ≤t := Real.sqrt_le_sqrt hvGram
  have tq : t^2=y := Real.sq_sqrt (hμ.le.trans hvGram)
  have H : |s-t| * Real.sqrt μ≤|x-y| := by
    by_cases hx : 0≤x
    · have sq : s^2=x := Real.sq_sqrt hx
      have E : x-y=(s-t)*(s+t) := by rw [←sq,←tq]; ring
      rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤s+t)]
      exact mul_le_mul_of_nonneg_left (tm.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) (abs_nonneg _)
    · have sx : s=0 := Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)
      rw [sx,zero_sub,abs_neg,abs_of_nonneg ty.le,abs_of_nonpos (by linarith [ty, hvGram] : x-y≤0)]
      exact (mul_le_mul_of_nonneg_left tm ty.le).trans (by nlinarith only [tq,le_of_not_ge hx])
  change |s/2-t/2|≤_
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have den := Real.sqrt_pos.mpr hμ
  have W : |s-t|≤((13/2:ℝ)*C*‖u-v‖)/Real.sqrt μ := (le_div_iff₀ den).2 (H.trans (areaFromSquaredSides_gram_Lipschitz u v C hC hu hv))
  exact (div_le_div_of_nonneg_right W (by norm_num)).trans_eq (by ring)

variable {Q T E H : ℕ→Type} {R : PhysicalFiniteRefinement Q T E H} {n : ℕ}
variable {K : Q n→Prop} {Ψ : Coord→Coord}

def actualThreeLengthRead (L : EdgeData) (tag : Option (Fin 2)→Vtx) : Fin 3→ℝ :=
  ![L (tag none) (tag (some 0)),L (tag none) (tag (some 1)),L (tag (some 0)) (tag (some 1))]

private theorem actualThreeLengthRead_sub_norm (L M : EdgeData) (tag : Option (Fin 2)→Vtx) :
    ‖actualThreeLengthRead L tag-actualThreeLengthRead M tag‖≤‖L-M‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (L-M))).2
  intro v
  have B (i j : Vtx) : ‖L i j-M i j‖≤‖L-M‖ :=
    (norm_le_pi_norm ((L-M) i) j).trans (norm_le_pi_norm (L-M) i)
  fin_cases v <;> exact B _ _

theorem actual_retained_same_hinge_proper_area_error
    (P : ActualOrientedLocalMesh R n K Ψ) (G : PhysicalGeodesicHistory R)
    (h : H n) (r : OriginalFullStarRetained R n K h) (t a ρ C μ D : ℝ)
    (ha : 0<a) (hC : 0≤C) (hμ : 0<μ)
    (actualBound : ‖originalRetainedNormalizedEnergy G n h t a‖≤C)
    (flatBound : ‖flatNormalizedCircuitData (P.rechartedIncidence h r) a‖≤C)
    (tangent : μ≤(P.rechartedPlane h r).triangle.gram.det/a^4)
    (increment : ‖originalRetainedNormalizedEnergy G n h t a-flatNormalizedCircuitData (P.rechartedIncidence h r) a‖≤D*ρ^2)
    (strict : ∀ i,(actualHingePlane R n h).edgeTangentDet ((R.registry n).indexedIncidence h i).after
      (G.squaredEdges n (R.incidentCell n h i) t)≠0) :
    |G.hingeArea n h t-(P.rechartedPlane h r).triangle.properArea|≤
      ((13/4:ℝ)*C/Real.sqrt μ*D)*a^2*ρ^2 := by
  let j := (R.registry n).headIndex h
  let X := P.rechartedIncidence h r j
  let T := (P.rechartedPlane h r).triangle
  let tag := X.afterHingeVertex
  let u := actualThreeLengthRead (originalRetainedNormalizedEnergy G n h t a j) tag
  let v := actualThreeLengthRead (flatNormalizedCircuitData (P.rechartedIncidence h r) a j) tag
  have eu (i : Fin 3) : a^2*u i=actualThreeLengthRead (G.squaredEdges n (R.incidentCell n h j) t) tag i := by
    fin_cases i <;> change a^2*((a^2)⁻¹* _)=_ <;> rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul] <;> rfl
  have ev (i : Fin 3) : a^2*v i=T.squaredSides i := by
    have W := X.afterHingeVertex_physical
    fin_cases i <;> change a^2*((a^2)⁻¹*flatPair _ _)=flatPair _ _ <;>
      rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),one_mul,W,W] <;> rfl
  have hu : ‖u‖≤C := by
    have B := actualThreeLengthRead_sub_norm (originalRetainedNormalizedEnergy G n h t a j) 0 tag
    change ‖u-0‖≤‖(originalRetainedNormalizedEnergy G n h t a j)-0‖ at B
    simp only [sub_zero] at B
    exact (B.trans (norm_le_pi_norm _ j)).trans actualBound
  have hv : ‖v‖≤C := by
    have B := actualThreeLengthRead_sub_norm (flatNormalizedCircuitData (P.rechartedIncidence h r) a j) 0 tag
    change ‖v-0‖≤‖(flatNormalizedCircuitData (P.rechartedIncidence h r) a j)-0‖ at B
    simp only [sub_zero] at B
    exact (B.trans (norm_le_pi_norm _ j)).trans flatBound
  have HG : gramDet v=T.gram.det/a^4 := by
    have eq : T.squaredSides=fun i=>a^2*v i := funext fun i=>(ev i).symm
    have H := T.squaredSides_gram
    rw [eq] at H
    have Z : gramDet (fun i=>a^2*v i)=a^4*gramDet v := by unfold gramDet; ring
    exact (eq_div_iff (pow_ne_zero _ ha.ne')).mpr (by rw [mul_comm,←Z]; exact H)
  have rA : G.hingeArea n h t=a^2*triangleArea u := by
    rw [←(P.original_actual_retained_hinge_response G h r t strict).1,←triangleArea_scale a]
    apply congrArg triangleArea
    funext i
    exact (eu i).symm
  have rF : T.properArea=a^2*triangleArea v := by
    rw [T.properArea_eq_intrinsic,←triangleArea_scale a]
    apply congrArg triangleArea
    funext i
    exact (ev i).symm
  have H := actual_triangleArea_Lipschitz_from_flat_Gram u v C μ hC hμ hu hv (by rw [HG]; exact tangent)
  have delta : ‖u-v‖≤D*ρ^2 :=
    (actualThreeLengthRead_sub_norm _ _ tag).trans ((norm_le_pi_norm _ j).trans increment)
  change |G.hingeArea n h t-T.properArea|≤_
  rw [rA,rF,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg a)]
  exact (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left delta (by positivity))) (sq_nonneg a)).trans_eq (by ring)

#print axioms areaFromSquaredSides_gram_Lipschitz
#print axioms actual_triangleArea_Lipschitz_from_flat_Gram
#print axioms actual_retained_same_hinge_proper_area_error
end
end SAQG.Sections.Gravity.ReggeInterpolation
