import Causal.NorthActionVariation

/-! Local pole work at the actual north hinge (wedge:row).  The full
row sums the contributions from all five interior hinges after the
assembled Schläfli cancellation. Here we compute the north piece as a
directional derivative, and keep the other contributions independent. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology
noncomputable section

def northPoleCoefficient (d : NorthLengthVariation) : ℝ :=
  (referenceVaried d .old (.shell .U)+referenceVaried d .new (.shell .U)-
    referenceVaried d .old .new)/(16*northArea d)

def northPoleImpulse : NorthLengthVariation := Pi.single 0 1

theorem north_pole_area_partial (d : NorthLengthVariation) (h : NativeBranchAt d) :
    HasDerivAt (fun t => northArea (northLine d northPoleImpulse t))
      (northPoleCoefficient d) 0 := by
  let a := referenceVaried d .old .new
  let b := referenceVaried d .old (.shell .U)
  let c := referenceVaried d .new (.shell .U)
  have E (t : ℝ) : northArea (northLine d northPoleImpulse t)=coneArea a b c 1 0 t := by
    unfold northArea coneArea squareLengthPath a b c
    congr 1 <;>
      simp [northLine,northPoleImpulse,oldLengthSlot,newLengthSlot,referenceVaried,
        northLengthChange,Pi.add_apply,add_assoc]
  have pos : 0<triangleDiscriminant (squareLengthPath a 1 0) (squareLengthPath b 0 0) c := by
    simpa only [a,b,c,squareLengthPath,zero_mul,add_zero,north_area_discriminant] using
      (mul_pos (by norm_num : (0:ℝ)<4) (north_hinge_det_pos d h))
  have EQ : northPoleCoefficient d = coneAreaSlope a b c 1 0 0 := by
    unfold northPoleCoefficient coneAreaSlope coneNumerator coneArea squareLengthPath a b c northArea
    simp
  exact EQ.symm ▸ (cone_area_derivative a b c 1 0 0 pos).congr_of_eventuallyEq (Filter.Eventually.of_forall E)

theorem north_pole_coefficient_smooth (n : WithTop ℕ∞) (d : NorthLengthVariation)
    (h : NativeBranchAt d) : ContDiffAt ℝ n northPoleCoefficient d := by
  have A : 0<northArea d := by
    unfold northArea hingeArea
    rw [north_area_discriminant]
    exact div_pos (Real.sqrt_pos.2 (mul_pos (by norm_num) (north_hinge_det_pos d h))) (by norm_num)
  unfold northPoleCoefficient
  exact ((((north_length_entry_smooth n .old (.shell .U)).add
    (north_length_entry_smooth n .new (.shell .U))).sub (north_length_entry_smooth n .old .new)).contDiffAt).div
      (contDiffAt_const.mul (north_area_jointly_smooth n d h)) (mul_ne_zero (by norm_num) A.ne')

def northPoleWork (charge : ℝ) (d : NorthLengthVariation) : ℝ :=
  charge*northPoleCoefficient d*northLengthDefect d

def northTurnDirection (d v : NorthLengthVariation) (k : Fin 3) : ℝ :=
  northTurnVariation d k
    (deriv (fun t => northU (northLine d v t) k) 0)
    (deriv (fun t => northV (northLine d v t) k) 0)
    (deriv (fun t => northCross (northLine d v t) k) 0)

def northDefectDirection (d v : NorthLengthVariation) : ℝ :=
  northTurnDirection d v 0+northTurnDirection d v 1+northTurnDirection d v 2

theorem north_turn_directional_length_action (S : Set NorthLengthVariation) (openS : IsOpen S)
    (onS : ∀ d∈S, NativeBranchAt d) (d v : NorthLengthVariation) (hd : d∈S) (k : Fin 3) :
    HasDerivAt (fun t => northLengthTurn (northLine d v t) k) (northTurnDirection d v k) 0 := by
  have z : northLine d v 0=d := by simp [northLine]
  have hn : northLine d v 0∈S := by simpa only [z] using hd
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), northLine d v t∈S :=
    (north_line_smooth 1 d v).continuous.continuousAt.eventually (openS.mem_nhds hn)
  refine (measured_north_turn_direction S openS onS d v hd k).congr_of_eventuallyEq ?_
  filter_upwards [ev] with t ht
  exact north_length_turn_is_native _ (onS _ ht) k

theorem north_defect_directional_length_action (S : Set NorthLengthVariation) (openS : IsOpen S)
    (onS : ∀ d∈S, NativeBranchAt d) (d v : NorthLengthVariation) (hd : d∈S) :
    HasDerivAt (fun t => northLengthDefect (northLine d v t)) (northDefectDirection d v) 0 := by
  have H := north_turn_directional_length_action S openS onS d v hd
  exact (((H 0).add (H 1)).add (H 2))

/-- Exact contribution of the measured north ring to the assembled
directional pole Hessian. A nonzero defect term is retained off flatness;
there is no separate assumption that the isolated term obeys Schläfli. -/
theorem north_contribution_to_pole_row (S : Set NorthLengthVariation) (openS : IsOpen S)
    (onS : ∀ d∈S, NativeBranchAt d) (charge : ℝ) (d v : NorthLengthVariation) (hd : d∈S) :
    HasDerivAt (fun t => northPoleWork charge (northLine d v t))
      (charge*(deriv (fun t => northPoleCoefficient (northLine d v t)) 0*northLengthDefect d+
        northPoleCoefficient d*northDefectDirection d v)) 0 := by
  have z : northLine d v 0=d := by simp [northLine]
  have hfun : ContDiffAt ℝ 1 northPoleCoefficient (northLine d v 0) := by
    rw [z]
    exact north_pole_coefficient_smooth 1 d (onS d hd)
  have D : HasDerivAt (fun t => northPoleCoefficient (northLine d v t))
      (deriv (fun t => northPoleCoefficient (northLine d v t)) 0) 0 :=
    ((hfun.comp 0 (north_line_smooth 1 d v).contDiffAt).differentiableAt
      (by norm_num)).hasDerivAt
  have h := (D.mul (north_defect_directional_length_action S openS onS d v hd)).const_mul charge
  simpa only [Pi.mul_apply,z,northPoleWork,mul_assoc] using h

#print axioms north_pole_area_partial
#print axioms north_contribution_to_pole_row

end
end SAQG.Causal.FacetTransport
