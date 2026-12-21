import Causal.ActualHeightRegistration

/-! Same nonsymmetric shell, real arc of flat embeddings, all five
closed stars. The proof uses a symbolic projection along the tip line:
it does not interpolate the discrete checked registrations. -/
namespace SAQG.Causal.FacetTransport
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2700000

def heightDifference (u v : ℝ×ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ×ℝ :=
  (u.1-v.1,u.2.1-v.2.1,u.2.2.1-v.2.2.1,u.2.2.2-v.2.2.2)

theorem real_height_sq_symmetric (x y : ℝ) (i j : TentVertex) :
    realHeightSq x y i j=realHeightSq x y j i := by
  unfold realHeightSq referenceMetric obliqueEuclidean referenceTiltForm
  dsimp only
  ring

theorem actual_all_height_length_read (x y : ℝ) (i j : TentVertex) :
    referenceVaried (heightRegistration x y) i j=realHeightSq x y i j := by
  have P : heightRegistration x y 0=realHeightSq x y .old .new-(referenceSquared ℚ .old .new:ℝ) := rfl
  have O (l : Link) : heightRegistration x y (oldLengthSlot l) =
      realHeightSq x y .old (.shell l)-(referenceSquared ℚ .old (.shell l):ℝ) := by
    cases l <;> rfl
  have N (l : Link) : heightRegistration x y (newLengthSlot l) =
      realHeightSq x y .new (.shell l)-(referenceSquared ℚ .new (.shell l):ℝ) := by
    cases l <;> rfl
  have A : referenceVaried (heightRegistration x y) .old .new=realHeightSq x y .old .new := by
    rw [referenceVaried,northLengthChange,P]
    ring
  have B (l : Link) : referenceVaried (heightRegistration x y) .old (.shell l) =
      realHeightSq x y .old (.shell l) := by
    rw [referenceVaried,northLengthChange,O]
    ring
  have C (l : Link) : referenceVaried (heightRegistration x y) .new (.shell l) =
      realHeightSq x y .new (.shell l) := by
    rw [referenceVaried,northLengthChange,N]
    ring
  cases i with
  | old =>
    cases j with
    | old => rw [referenceLength_diag]; simp [realHeightSq,referenceMetric,obliqueEuclidean,referenceTiltForm]
    | new => exact A
    | shell l => exact B l
  | new =>
    cases j with
    | old => exact (referenceLength_symm _ _ _).trans (A.trans (real_height_sq_symmetric x y _ _))
    | new => rw [referenceLength_diag]; simp [realHeightSq,referenceMetric,obliqueEuclidean,referenceTiltForm]
    | shell l => exact C l
  | shell k =>
    cases j with
    | old => exact (referenceLength_symm _ _ _).trans ((B k).trans (real_height_sq_symmetric x y _ _))
    | new => exact (referenceLength_symm _ _ _).trans ((C k).trans (real_height_sq_symmetric x y _ _))
    | shell l =>
      rw [varying_fixes_shell]
      exact (actual_height_sq_rat_cast .first (.shell k) (.shell l)).symm

def heightTangent : ℝ×ℝ×ℝ×ℝ := (1,0,0,0)
def actualShellVector (i : Link) : ℝ×ℝ×ℝ×ℝ := obliqueReferencePoint ℝ (.shell i)
def heightMetricA : ℝ := referenceMetric heightTangent heightTangent

theorem height_metric_a_value : heightMetricA=91/50000 := by
  norm_num [heightMetricA,heightTangent,referenceMetric,referenceAlpha,obliqueEuclidean,referenceTiltForm]

theorem height_metric_a_pos : 0<heightMetricA := by rw [height_metric_a_value]; norm_num

theorem actual_height_metric_polarization (x y : ℝ) (b i j : TentVertex) :
    (realHeightSq x y b i+realHeightSq x y b j-realHeightSq x y i j)/2 =
      referenceMetric (heightDifference (realHeightPoint x y i) (realHeightPoint x y b))
        (heightDifference (realHeightPoint x y j) (realHeightPoint x y b)) := by
  unfold realHeightSq heightDifference referenceMetric obliqueEuclidean referenceTiltForm
  dsimp only
  ring

def heightShellApex (x : ℝ) (u : ℝ×ℝ×ℝ×ℝ) : ℝ×ℝ×ℝ×ℝ := (u.1-x,u.2.1,u.2.2.1,u.2.2.2)
def heightPoleDifference (x y : ℝ) : ℝ×ℝ×ℝ×ℝ := (y-x,0,0,0)

theorem actual_height_diff_old_shell (x y : ℝ) (i : Link) :
    heightDifference (realHeightPoint x y (.shell i)) (realHeightPoint x y .old)=
      heightShellApex x (actualShellVector i) := by
  simp [heightDifference,realHeightPoint,heightShellApex,actualShellVector]

theorem actual_height_diff_new_shell (x y : ℝ) (i : Link) :
    heightDifference (realHeightPoint x y (.shell i)) (realHeightPoint x y .new)=
      heightShellApex y (actualShellVector i) := by
  simp [heightDifference,realHeightPoint,heightShellApex,actualShellVector]

theorem actual_height_diff_pole (x y : ℝ) :
    heightDifference (realHeightPoint x y .new) (realHeightPoint x y .old)=heightPoleDifference x y := by
  simp [heightDifference,realHeightPoint,heightPoleDifference]

theorem actual_height_pole_norm (x y : ℝ) :
    realHeightSq x y .old .new=heightMetricA*(y-x)^2 := by
  unfold realHeightSq realHeightPoint heightMetricA heightTangent referenceMetric referenceTiltForm obliqueEuclidean
  dsimp only
  ring

private theorem height_apex_expand (x : ℝ) (u v : ℝ×ℝ×ℝ×ℝ) :
    referenceMetric (heightShellApex x u) (heightShellApex x v)=
      referenceMetric u v-x*referenceMetric u heightTangent-
      x*referenceMetric heightTangent v+x^2*heightMetricA := by
  rcases u with ⟨u₀,u₁,u₂,u₃⟩
  rcases v with ⟨v₀,v₁,v₂,v₃⟩
  simp only [heightShellApex,heightTangent,heightMetricA,referenceMetric,obliqueEuclidean,referenceTiltForm]
  ring

private theorem height_apex_pole_left (x y : ℝ) (u : ℝ×ℝ×ℝ×ℝ) :
    referenceMetric (heightShellApex x u) (heightPoleDifference x y)=
      (y-x)*(referenceMetric u heightTangent-x*heightMetricA) := by
  rcases u with ⟨u₀,u₁,u₂,u₃⟩
  simp only [heightShellApex,heightPoleDifference,heightTangent,heightMetricA,referenceMetric,obliqueEuclidean,referenceTiltForm]
  ring

private theorem height_apex_pole_right (x y : ℝ) (v : ℝ×ℝ×ℝ×ℝ) :
    referenceMetric (heightPoleDifference x y) (heightShellApex x v)=
      (y-x)*(referenceMetric heightTangent v-x*heightMetricA) := by
  rcases v with ⟨v₀,v₁,v₂,v₃⟩
  simp only [heightShellApex,heightPoleDifference,heightTangent,heightMetricA,referenceMetric,obliqueEuclidean,referenceTiltForm]
  ring

def actualHeightProjected (i j : Link) : ℝ :=
  referenceMetric (actualShellVector i) (actualShellVector j)-
  referenceMetric (actualShellVector i) heightTangent*referenceMetric heightTangent (actualShellVector j)/heightMetricA

theorem actual_all_height_projected_pole_formula {x y : ℝ} (H : x<y) (i j : Link) :
    registeredPoleGram (heightRegistration x y) i j=actualHeightProjected i j := by
  unfold registeredPoleGram poleGramOf poleApexOf
  simp only [actual_all_height_length_read,actual_height_metric_polarization]
  simp only [actual_height_diff_old_shell,actual_height_diff_pole,actual_height_pole_norm]
  rw [height_apex_expand,height_apex_pole_left,height_apex_pole_right]
  unfold actualHeightProjected
  field_simp [height_metric_a_pos.ne', (sub_pos.2 H).ne']
  ring

theorem actual_all_height_projected_pole {x y : ℝ} (H : x<y) (i j : Link) :
    registeredPoleGram (heightRegistration x y) i j=registeredPoleGram 0 i j := by
  have D := actual_height_registration_reads_concrete .first
  norm_num [chronOld,chronNew] at D
  rw [actual_first_chronological_reference] at D
  have F := actual_all_height_projected_pole_formula (show (1:ℝ)<2 by norm_num) i j
  rw [D] at F
  exact (actual_all_height_projected_pole_formula H i j).trans F.symm

theorem actual_all_height_projected_star {x y : ℝ} (H : x<y) (h i j : Link) :
    registeredStarGram (heightRegistration x y) h i j=registeredStarGram 0 h i j := by
  simp only [registeredStarGram,starGramOf,actual_all_height_projected_pole H]

theorem actual_all_height_closed_branch {x y : ℝ} (H : x<y) :
    ClosedBranchAt (heightRegistration x y) := by
  have A : 0<referenceVaried (heightRegistration x y) .old .new := by
    rw [actual_all_height_length_read,actual_height_pole_norm]
    exact mul_pos height_metric_a_pos (pow_pos (sub_pos.2 H) _)
  refine ⟨⟨A,?_⟩,?_⟩
  · intro h
    simp only [eqRaySq,eqPoleSq,eqGap,eqCross,actual_all_height_projected_star H,actual_all_height_projected_pole H]
    exact (actual_closed_reference_branch.1.2 h)
  · intro b
    simp only [polarRayU,polarRayV,polarGap,polarCross,actual_all_height_projected_star H,actual_all_height_projected_pole H]
    exact (actual_closed_reference_branch.2 b)

theorem actual_all_height_closed_defects_zero {x y : ℝ} (H : x<y) (h : ClosedHingeIndex) :
    closedDefect (heightRegistration x y) h=0 := by
  have E : closedDefect (heightRegistration x y) h=closedDefect 0 h := by
    cases h <;>
      simp only [closedDefect,polarDefect,polarTurn,polarRayU,polarRayV,polarCross,
        eqDefect,eqTurn,eqRaySq,eqPoleSq,eqCross,actual_all_height_projected_star H]
  rw [E,actual_closed_defects_reference_zero]


/-- Every actual closed hinge has its proper area linear in the
positive width, rather than a fixed, fictitious area at zero width. -/
theorem actual_all_height_closed_area_scales {x y : ℝ} (H : x<y) (h : ClosedHingeIndex) :
    closedArea (heightRegistration x y) h=(y-x)*closedArea 0 h := by
  have p := (actual_all_height_closed_branch H).1.1
  have p₀ := actual_closed_reference_branch.1.1
  have S : referenceVaried (heightRegistration x y) .old .new=heightMetricA*(y-x)^2 := by
    rw [actual_all_height_length_read,actual_height_pole_norm]
  have R := actual_height_registration_reads_concrete .first
  norm_num [chronOld,chronNew] at R
  rw [actual_first_chronological_reference] at R
  have A₀ : referenceVaried 0 .old .new=heightMetricA := by
    rw [← R,actual_all_height_length_read,actual_height_pole_norm]
    ring
  unfold closedArea hingeArea
  rw [actual_closed_area_discriminant _ h p.ne', actual_closed_area_discriminant _ h p₀.ne',
    S,A₀,actual_all_height_projected_pole H]
  rw [show 4*(heightMetricA*(y-x)^2)*registeredPoleGram 0 (closedLink h) (closedLink h)=
    (y-x)^2*(4*heightMetricA*registeredPoleGram 0 (closedLink h) (closedLink h)) by ring]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.2 H.le)]
  ring

/-- Every strict exterior in this real family has an actual stationary
pole without assuming the equation to be solved. -/
theorem actual_all_height_pole_stationary {x y : ℝ} (H : x<y)
    (B : ExteriorBranchAt (heightRegistration x y)) (c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    actualPoleMap c a (heightRegistration x y)=0 := by
  rw [(actual_pole_equation_at_strict_lengths _ (actual_all_height_closed_branch H) B c a).self_of_nhds]
  simp only [closedPoleWork,actual_all_height_closed_defects_zero H,mul_zero,Finset.sum_const_zero]

#print axioms actual_all_height_length_read
#print axioms actual_all_height_projected_pole
#print axioms actual_all_height_closed_defects_zero
#print axioms actual_all_height_closed_area_scales
#print axioms actual_all_height_pole_stationary
end
end SAQG.Causal.FacetTransport
