import Causal.Section12NativeWedgeWeights
/-! Polar contribution of the actual measured action on a tilted line:
all three triangles with normalized dyadic Gram derivative. -/
namespace SAQG.Causal.FacetTransport
open SAQG.Causal.Section12
noncomputable section
set_option maxHeartbeats 820000
local notation "M" => middleMetricLinear

def latDyadBracket (d : NorthLengthVariation) (r s : LinkData ℝ) (i j k : Link) :=
  let G := registeredPoleGram d; let T := registeredStarGram d i
  let R := hatColumn G i r; let S := hatColumn G i s
  wedgeBracket (R j) (R k) (S j) (S k) (T j j) (T k k) (T j k)

def poleFactor (p : Bool) (h : ℝ) : ℝ := if p then -(1+h) else 1-h

theorem actual_first_pole_relation (h b : ℝ) (p : Bool) :
    lineFirstRay h b (starPole p)=poleFactor p h•(lineFirstDrop b northAxis) := by
  have U : actualShellVector .U=northAxis := rfl
  have V : actualShellVector .V= -northAxis := by ext <;> norm_num [actualShellVector,obliqueReferencePoint,northAxis]
  cases p <;> simp only [starPole,Bool.false_eq_true,if_false,if_true,lineFirstRay,lineShifted,U,V,
    map_neg,map_sub,map_smul,poleFactor] <;> module

theorem actual_first_equator_relation (h b : ℝ) :
    lineFirstRay h b .E₁+lineFirstRay h b .E₂+lineFirstRay h b .E₃=
      (-3*h)•(lineFirstDrop b northAxis) := by
  have E : actualShellVector .E₁+actualShellVector .E₂+actualShellVector .E₃=0 := by
    ext <;> norm_num [actualShellVector,obliqueReferencePoint]
  exact (twice_projected_relations (lineFirstDrop b) _ _ _ northAxis E h).1

theorem actual_second_polar_equator_relation {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (H : |h|<1) (p : Bool) :
    let F := bothDrop h b (starPole p)
    F (lineShifted h .E₁)+F (lineShifted h .E₂)+F (lineShifted h .E₃)=0 := by
  let p' := starPole p
  let r := lineFirstRay h b p'
  let T := secondDrop h b p'
  have Q := (C.2 p).1
  rw [native_tilted_first_gram W A] at Q
  have k : T r=0 := rayDrop_kills _ _ Q.ne'
  have n : poleFactor p h≠0 := by
    obtain ⟨u,v⟩ := abs_lt.mp H
    cases p <;> simp [poleFactor] <;> linarith
  have e : T (lineFirstRay h b p')=0 := k
  rw [actual_first_pole_relation h b p,map_smul] at e
  have z := (smul_eq_zero.mp e).resolve_left n
  dsimp only
  rw [(native_shifted_ray_sums h b p').1]
  change (-3*h)•T (lineFirstDrop b northAxis)=0
  rw [z,smul_zero]

theorem actual_polar_hat_sum {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (H : |h|<1)
    (p : Bool) (r : LinkData ℝ) :
    let d := lateralLineRegistration x y h b
    equatorSum (hatColumn (registeredPoleGram d) (starPole p) r)=
      equatorSum r +3*h*r (starPole p)/poleFactor p h := by
  let u := lineFirstRay h b (starPole p)
  let z := lineFirstDrop b northAxis
  let e := lineFirstRay h b
  let F := M u
  have Q := (C.2 p).1
  rw [native_tilted_first_gram W A] at Q
  have hz : poleFactor p h≠0 := by
    obtain ⟨v,w⟩ := abs_lt.mp H;cases p <;> simp [poleFactor] <;> linarith
  have L := congrArg F (actual_first_equator_relation h b)
  have U := congrArg F (actual_first_pole_relation h b p)
  change F (e .E₁+e .E₂+e .E₃)=F ((-3*h)•z) at L
  change F u= F (poleFactor p h•z) at U
  simp only [map_add,map_smul,smul_eq_mul] at L U
  dsimp only
  unfold equatorSum hatColumn
  simp only [native_tilted_first_gram W A]
  rw [middle_metric_symm (e .E₁) u,middle_metric_symm (e .E₂) u,middle_metric_symm (e .E₃) u]
  change r _-F (e .E₁)*r _/(F u)+(r _-F (e .E₂)*r _/(F u))+(r _-F (e .E₃)*r _/(F u))=_
  have L' : (F (e .E₁)+F (e .E₂)+F (e .E₃))*poleFactor p h=(-3*h)*F u := by rw [L,U];ring
  have nn : F u≠0 := Q.ne'
  field_simp [nn,hz]
  linear_combination -r (starPole p)*L'

theorem actual_three_dyad_brackets {x y h b : ℝ} (W : x<y) (A : lineA b≠0)
    (C : ClosedBranchAt (lateralLineRegistration x y h b)) (H : |h|<1)
    (p : Bool) (r s : LinkData ℝ) :
    let d := lateralLineRegistration x y h b
    let B := latDyadBracket d r s (starPole p)
    B .E₁ .E₂+B .E₁ .E₃+B .E₂ .E₃=
      (equatorSum r+3*h*r (starPole p)/poleFactor p h)*
      (equatorSum s+3*h*s (starPole p)/poleFactor p h)/2 := by
  let d := lateralLineRegistration x y h b
  let i := starPole p
  let T := registeredStarGram d i
  let v := fun l => bothDrop h b i (lineShifted h l)
  have q := (C.2 p).1.ne'
  have E (j k) : T j k=M (v j) (v k) := native_tilted_second_gram W A _ _ _ q
  have V : v .E₁+v .E₂+v .E₃=0 := actual_second_polar_equator_relation W A C H p
  have L (j) := congrArg (M (v j)) V
  simp only [map_add,map_zero] at L
  have ga : T .E₁ .E₂+T .E₁ .E₃ = -T .E₁ .E₁ := by simp only [E];linarith [L .E₁]
  have gb : T .E₁ .E₂+T .E₂ .E₃ = -T .E₂ .E₂ := by simp only [E];rw [middle_metric_symm (v .E₁) (v .E₂)];linarith [L .E₂]
  have gc : T .E₁ .E₃+T .E₂ .E₃ = -T .E₃ .E₃ := by simp only [E];rw [middle_metric_symm (v .E₁) (v .E₃),middle_metric_symm (v .E₂) (v .E₃)];linarith [L .E₃]
  have n₁ : T .E₁ .E₁≠0 := ((C.2 p).2 2).1.ne'
  have n₂ : T .E₂ .E₂≠0 := ((C.2 p).2 0).1.ne'
  have n₃ : T .E₃ .E₃≠0 := ((C.2 p).2 1).1.ne'
  dsimp only
  rw [←actual_polar_hat_sum W A C H p r,←actual_polar_hat_sum W A C H p s]
  apply polar_star_sum <;> assumption

#print axioms actual_first_pole_relation
#print axioms actual_first_equator_relation
#print axioms actual_second_polar_equator_relation
#print axioms actual_polar_hat_sum
#print axioms actual_three_dyad_brackets
end
end SAQG.Causal.FacetTransport
