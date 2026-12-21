import Causal.Section12NativeTiltJets
import Causal.ActualFlatClosedStarJets
import Causal.ActualOpenPoleSchlafli
/-! Five true defects vanish at the *finite* tilted registered table;
this is not a first-jet flatness postulate. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
def latTipDir (q : ℝ) : TipDirections :=
  let z := flatWardAmbientRead ((q:ℝ)•northAxis)
  ![z.t,z.e₁,z.e₂,z.polar]
theorem latTip_realizes (q : ℝ) :
    flatWardLiftCovector (cutTipCovector (latTipDir q))=q•northAxis := by
  ext <;> norm_num [cutTipCovector,latTipDir,northAxis,flatWardAmbientRead,flatWardLiftCovector,
      heightTangent,referenceAlpha,referenceMetric,referenceTiltForm,obliqueEuclidean,
      actualShellVector,obliqueReferencePoint,smul_eq_mul] <;> ring

def lateralStep (x y q r : ℝ) : ActualFlatClosedStep :=
  ⟨x,y,0,latTipDir q,latTipDir r⟩

theorem finite_flat_points (x y q r t : ℝ) (i : TentVertex) :
    (lateralStep x y q r).point t i=lateralPoint x y (t*q) (t*r) i := by
  cases i with
  | old => simp [lateralStep,ActualFlatClosedStep.point,actualFlatMiddleStepPoint,
       flatWardTip,lateralPoint,latTip_realizes,northAxis,heightTangent]
  | new => simp [lateralStep,ActualFlatClosedStep.point,actualFlatMiddleStepPoint,
       flatWardTip,lateralPoint,latTip_realizes,northAxis,heightTangent]
  | shell i =>
     simp [lateralStep,ActualFlatClosedStep.point,actualFlatMiddleStepPoint,flatWardShell,flatWardShellVelocity,lateralPoint]

theorem finite_flat_gram_table (x y q r t : ℝ) :
    (lateralStep x y q r).sq t=referenceVaried (lateralRegistration x y (t*q) (t*r)) := by
  funext i j
  unfold ActualFlatClosedStep.sq
  rw [finite_flat_points,finite_flat_points,actual_lateral_length_read]
  rfl

private theorem finite_flat_proj {x y q r t : ℝ}
    (C : ClosedBranchAt (lateralRegistration x y (t*q) (t*r)))
    (h : ClosedHingeIndex) (i j : Link) :
    (lateralStep x y q r).proj (closedLink h) i j t=
      registeredStarGram (lateralRegistration x y (t*q) (t*r)) (closedLink h) i j := by
  rw [←ActualFlatClosedStep.cone_projection_of_actual_flat_sq,finite_flat_gram_table]
  exact (two_hinge_projections_agree _ _ _ _ C.1.1.ne' (closed_hinge_denominator_positive _ C h).ne').symm

theorem finite_flat_defects_near {x y : ℝ} (A : 1≤x) (W : x<y) (Z : y≤3) (q r : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0,
      ∀ h, closedDefect (lateralRegistration x y (t*q) (t*r)) h=0 := by
  let D := lateralStep x y q r
  let d := fun t => lateralRegistration x y (t*q) (t*r)
  have Cc : Continuous (fun t : ℝ => (t*q,t*r)) := by fun_prop
  have Ct := (actual_lateral_registration_continuous x y).comp Cc
  have L : Tendsto d (𝓝 (0:ℝ)) (𝓝 (heightRegistration x y)) := by
    have J := Ct.continuousAt (x:=(0:ℝ))
    change Tendsto d (𝓝 0) (𝓝 (lateralRegistration x y (0*q) (0*r))) at J
    simpa only [zero_mul,lateral_registration_at_axis] using J
  have B := L.eventually (actual_closed_strict_branch_eventually _ (actual_all_height_closed_branch W))
  rw [Filter.eventually_all]
  intro h
  have R (t : ℝ) (C : ClosedBranchAt (d t)) (i j : Link) :
    D.turn (closedLink h) i j t =
    canonicalGramTurn (registeredStarGram (d t) (closedLink h) i i)
      (registeredStarGram (d t) (closedLink h) j j) (registeredStarGram (d t) (closedLink h) i j) := by
    change canonicalGramTurn (D.proj _ _ _ t) (D.proj _ _ _ t) (D.proj _ _ _ t)=_
    rw [finite_flat_proj C h,finite_flat_proj C h,finite_flat_proj C h]
  cases h with
  | inl b =>
    filter_upwards [B,D.polar_closed_angles_near A W Z b] with t C H
    change D.turn (closedLink (.inl b)) _ _ t+D.turn (closedLink (.inl b)) _ _ t+
      D.turn (closedLink (.inl b)) _ _ t=0 at H
    rw [R t C,R t C,R t C] at H
    change (polarTurn (d t) b 0+polarTurn (d t) b 1)+polarTurn (d t) b 2=0
    change polarTurn (d t) b 2+polarTurn (d t) b 0+polarTurn (d t) b 1=0 at H
    linarith
  | inr k =>
    filter_upwards [B,D.equatorial_closed_angles_near A W Z k] with t C H
    dsimp only at H
    change D.turn (closedLink (.inr k)) _ _ t+D.turn (closedLink (.inr k)) _ _ t+
      (D.turn (closedLink (.inr k)) _ _ t+D.turn (closedLink (.inr k)) _ _ t)=0 at H
    rw [R t C,R t C,R t C,R t C] at H
    change (eqTurn (d t) k false false+eqTurn (d t) k false true)+
      (eqTurn (d t) k true false+eqTurn (d t) k true true)=0
    change eqTurn (d t) k true false+eqTurn (d t) k true true+
      (eqTurn (d t) k false false+eqTurn (d t) k false true)=0 at H
    linarith

theorem finite_flat_action_pole_row {x y : ℝ} (A : 1≤x) (W : x<y) (Z : y≤3)
    (q r c : ℝ) (a : RegisteredOpenHinge→ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v : NorthLengthVariation,
      let d := lateralRegistration x y (t*q) (t*r)
      fderiv ℝ (actualPoleMap c a) d v=
        c*∑ h : ClosedHingeIndex, closedAreaPole d h*closedDefectSlope d v h := by
  have C : Continuous (fun t : ℝ => (t*q,t*r)) := by fun_prop
  have J := ((actual_lateral_registration_continuous x y).comp C).continuousAt (x:=(0:ℝ))
  change Tendsto (fun t : ℝ => lateralRegistration x y (t*q) (t*r)) (𝓝 0)
      (𝓝 (lateralRegistration x y (0*q) (0*r))) at J
  rw [zero_mul,zero_mul,lateral_registration_at_axis] at J
  filter_upwards [J.eventually (actual_closed_strict_branch_eventually _ (actual_all_height_closed_branch W)),
     J.eventually (actual_exterior_strict_branch_eventually _ (actual_all_height_exterior_branch A W Z)),
     finite_flat_defects_near A W Z q r] with t C B H
  intro v
  exact actual_flat_pole_row_at_strict_lengths _ _ C B H c a

#print axioms finite_flat_action_pole_row
#print axioms latTip_realizes
#print axioms finite_flat_points
#print axioms finite_flat_gram_table
#print axioms finite_flat_defects_near
end
end SAQG.Causal.FacetTransport
