import Causal.ActualMiddleTurnCancellation

/-! Pass from the true flat ambient path (whose shell lengths move only
at order two) to the exact *fixed-shell* eleven independent length
variation of the action. This proves the first differential of the
matched middle angle sum, not only a family with variable shell data. -/
namespace SAQG.Causal.FacetTransport
open Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 520000

def MiddleFirstJet (f g : ℝ→ℝ) : Prop :=
  f 0=g 0 ∧ ∃ s : ℝ, HasDerivAt f s 0 ∧ HasDerivAt g s 0

namespace MiddleFirstJet

theorem const (a : ℝ) : MiddleFirstJet (fun _ => a) (fun _ => a) :=
  ⟨rfl,0,hasDerivAt_const 0 a,hasDerivAt_const 0 a⟩

theorem add {f g u v : ℝ→ℝ} (F : MiddleFirstJet f g) (U : MiddleFirstJet u v) :
    MiddleFirstJet (fun t => f t+u t) (fun t => g t+v t) := by
  obtain ⟨e,s,sf,sg⟩ := F
  obtain ⟨h,r,ru,rv⟩ := U
  exact ⟨by simp only [e,h],s+r,sf.add ru,sg.add rv⟩

theorem sub {f g u v : ℝ→ℝ} (F : MiddleFirstJet f g) (U : MiddleFirstJet u v) :
    MiddleFirstJet (fun t => f t-u t) (fun t => g t-v t) := by
  obtain ⟨e,s,sf,sg⟩ := F
  obtain ⟨h,r,ru,rv⟩ := U
  exact ⟨by simp only [e,h],s-r,sf.sub ru,sg.sub rv⟩

theorem mul {f g u v : ℝ→ℝ} (F : MiddleFirstJet f g) (U : MiddleFirstJet u v) :
    MiddleFirstJet (fun t => f t*u t) (fun t => g t*v t) := by
  obtain ⟨e,s,sf,sg⟩ := F
  obtain ⟨h,r,ru,rv⟩ := U
  refine ⟨by simp only [e,h],s*u 0+f 0*r,sf.mul ru,?_⟩
  rw [e,h]
  exact sg.mul rv

theorem div {f g u v : ℝ→ℝ} (F : MiddleFirstJet f g) (U : MiddleFirstJet u v)
    (N : v 0≠0) : MiddleFirstJet (fun t => f t/u t) (fun t => g t/v t) := by
  obtain ⟨e,s,sf,sg⟩ := F
  obtain ⟨h,r,ru,rv⟩ := U
  refine ⟨by simp only [e,h],(s*u 0-f 0*r)/u 0^2,sf.div ru (h.trans_ne N),?_⟩
  rw [e,h]
  exact sg.div rv N

theorem sum {ι : Type*} (S : Finset ι) {f g : ι → ℝ→ℝ}
    (H : ∀ i∈S, MiddleFirstJet (f i) (g i)) :
    MiddleFirstJet (fun t => ∑ i ∈ S, f i t) (fun t => ∑ i ∈ S, g i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert j A ha ih =>
    have J := H j (Finset.mem_insert_self _ _)
    have K := ih (fun i hi => H i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using J.add K

end MiddleFirstJet

private theorem actual_middle_sq_differentiable (p q Q : ℝ) (u v : TipDirections) (i j : TentVertex) :
    Differentiable ℝ (fun t => actualFlatMiddleStepSq p q Q u v t i j) := by
  have D (k : TentVertex) : Differentiable ℝ (fun t => actualFlatMiddleStepPoint p q Q u v t k) := by
    cases k <;> unfold actualFlatMiddleStepPoint flatWardTip flatWardShell <;> fun_prop
  have A := D i
  have B := D j
  unfold actualFlatMiddleStepSq flatWardSquaredEdge referenceMetric referenceTiltForm obliqueEuclidean
  fun_prop

private theorem actual_middle_sq_symm (p q Q : ℝ) (u v : TipDirections) (i j : TentVertex) (t : ℝ) :
    actualFlatMiddleStepSq p q Q u v t i j=actualFlatMiddleStepSq p q Q u v t j i := by
  let a := actualFlatMiddleStepPoint p q Q u v t i
  let b := actualFlatMiddleStepPoint p q Q u v t j
  change middleMetricLinear (a-b) (a-b)=middleMetricLinear (b-a) (b-a)
  rw [← neg_sub]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]

def actualFlatMiddleVariation (p q Q : ℝ) (u v : TipDirections) : NorthLengthVariation :=
  let d i j := deriv (fun t => actualFlatMiddleStepSq p q Q u v t i j) 0
  ![d .old .new,d .old (.shell .E₁),d .old (.shell .E₂),d .old (.shell .E₃),d .old (.shell .U),
    d .old (.shell .V),d .new (.shell .E₁),d .new (.shell .E₂),d .new (.shell .E₃),d .new (.shell .U),
    d .new (.shell .V)]

private theorem actual_flat_middle_diag_sq_zero (p q Q : ℝ) (u v : TipDirections)
    (i : TentVertex) (t : ℝ) : actualFlatMiddleStepSq p q Q u v t i i=0 := by
  unfold actualFlatMiddleStepSq flatWardSquaredEdge
  rw [sub_self]
  change middleMetricLinear 0 0=0
  simp

theorem actual_flat_middle_variation_reads_each_length (p q Q : ℝ) (u v : TipDirections)
    (i j : TentVertex) :
    northLengthChange (actualFlatMiddleVariation p q Q u v) i j =
      deriv (fun t => actualFlatMiddleStepSq p q Q u v t i j) 0 := by
  cases i with
  | old =>
    cases j with
    | old => simp [northLengthChange,actual_flat_middle_diag_sq_zero]
    | new => rfl
    | shell i => cases i <;> rfl
  | new =>
    cases j with
    | old =>
      simp_rw [actual_middle_sq_symm p q Q u v .new .old]
      rfl
    | new => simp [northLengthChange,actual_flat_middle_diag_sq_zero]
    | shell i => cases i <;> rfl
  | shell i =>
    cases j with
    | old => simp_rw [actual_middle_sq_symm p q Q u v (.shell i) .old]; cases i <;> rfl
    | new => simp_rw [actual_middle_sq_symm p q Q u v (.shell i) .new]; cases i <;> rfl
    | shell j => exact (actual_flat_ward_shell_lengths_stationary Q i j).deriv.symm

theorem actual_middle_flat_same_first_jet (p q Q : ℝ) (u v : TipDirections) (i j : TentVertex) :
    MiddleFirstJet (fun t => actualFlatMiddleStepSq p q Q u v t i j)
      (fun t => referenceVaried (northLine (heightRegistration p q)
        (actualFlatMiddleVariation p q Q u v) t) i j) := by
  let g := northLengthChange (actualFlatMiddleVariation p q Q u v) i j
  refine ⟨?_,g,?_,reference_length_line_derivative _ _ i j⟩
  · simpa only [north_line_zero] using actual_middle_flat_step_sq_initial p q Q u v i j
  · change HasDerivAt (fun t => actualFlatMiddleStepSq p q Q u v t i j)
      (northLengthChange (actualFlatMiddleVariation p q Q u v) i j) 0
    rw [actual_flat_middle_variation_reads_each_length p q Q u v i j]
    exact ((actual_middle_sq_differentiable p q Q u v i j) 0).hasDerivAt

private theorem middle_projection_jet_from_all_lengths
    (f g : ℝ→TentVertex→TentVertex→ℝ) (H : ∀ i j, MiddleFirstJet (fun t => f t i j) (fun t => g t i j))
    (h : RegisteredOpenHinge) (r s : TentVertex) (N : registeredExteriorTangentDetOf (g 0) h≠0) :
    MiddleFirstJet (fun t => registeredExteriorGramOf (f t) h r s)
      (fun t => registeredExteriorGramOf (g t) h r s) := by
  let b := h.base
  let i := TentVertex.shell h.edge.first
  let j := TentVertex.shell h.edge.second
  have P (u v : TentVertex) : MiddleFirstJet (fun t => apexGram (f t) b u v)
      (fun t => apexGram (g t) b u v) := ((H b u).add (H b v)).sub (H u v) |>.div
          (MiddleFirstJet.const 2) (by norm_num)
  have D := ((P i i).mul (P j j)).sub ((P i j).mul (P i j))
  have N' : apexGram (g 0) b i i*apexGram (g 0) b j j-apexGram (g 0) b i j*apexGram (g 0) b i j≠0 := by
    simpa only [registeredExteriorTangentDetOf,apexGram,b,i,j,pow_two] using N
  have A := ((P j j).mul (P r i)).mul (P i s)
  have B := (P i j).mul (((P r i).mul (P j s)).add ((P r j).mul (P i s)))
  have C := ((P i i).mul (P r j)).mul (P j s)
  simpa only [registeredExteriorGramOf,apexGram,b,i,j,pow_two] using
    (P r s).sub (((A.sub B).add C).div D N')

private theorem middle_turn_jet_from_projections
    {u v g u' v' g' : ℝ→ℝ}
    (J : MiddleFirstJet u u') (K : MiddleFirstJet v v') (L : MiddleFirstJet g g')
    (U : 0<u' 0) (V : 0<v' 0) (D : 0<(g' 0)^2-u' 0*v' 0) :
    MiddleFirstJet (fun t => canonicalGramTurn (u t) (v t) (g t))
      (fun t => canonicalGramTurn (u' t) (v' t) (g' t)) := by
  obtain ⟨eu,du,HU,HU'⟩ := J
  obtain ⟨ev,dv,HV,HV'⟩ := K
  obtain ⟨eg,dg,HG,HG'⟩ := L
  have A := canonical_gram_turn_derivative (by rwa [eu]) (by rwa [ev])
    (by rwa [eu,ev,eg]) HU HV HG
  have B := canonical_gram_turn_derivative U V D HU' HV' HG'
  rw [eu,ev,eg] at A
  exact ⟨by simp only [eu,ev,eg],_,A,B⟩

private theorem actual_middle_turn_jet_fixed_shell {p q : ℝ} (P : 1≤p) (W : p<q) (Z : q≤3)
    (Q : ℝ) (u v : TipDirections) (α : RegisteredOpenHinge→ℝ) (h : RegisteredOpenHinge) :
    MiddleFirstJet (fun t => middleFlatRegisteredTurn (actualFlatMiddleStepSq p q Q u v t) α h)
      (fun t => registeredExteriorTurn α (northLine (heightRegistration p q)
        (actualFlatMiddleVariation p q Q u v) t) h) := by
  let f := actualFlatMiddleStepSq p q Q u v
  let g := fun t => referenceVaried (northLine (heightRegistration p q) (actualFlatMiddleVariation p q Q u v) t)
  have B := actual_all_height_exterior_branch P W Z
  have N : registeredExteriorTangentDetOf (g 0) h≠0 := by
    simpa only [g,north_line_zero,registeredExteriorTangentDet] using (B h).1.ne'
  have J (i j : TentVertex) := middle_projection_jet_from_all_lengths f g
    (actual_middle_flat_same_first_jet p q Q u v) h i j N
  unfold middleFlatRegisteredTurn registeredExteriorTurn
  apply (MiddleFirstJet.const (α h)).add
  apply MiddleFirstJet.sum
  intro s hs
  obtain ⟨U,V,D⟩ := (B h).2 s hs
  exact middle_turn_jet_from_projections (J _ _) (J _ _) (J _ _)
    (by simpa only [registeredExteriorGram,north_line_zero] using U)
    (by simpa only [registeredExteriorGram,north_line_zero] using V)
    (by simpa only [registeredExteriorGram,north_line_zero] using D)

theorem actual_middle_fixed_shell_angle_sum_first_derivative {x m y : ℝ}
    (X : 1≤x) (W : x<m) (V : m<y) (Y : y≤3)
    (Q : ℝ) (u v w : TipDirections) (α β : RegisteredOpenHinge→ℝ) (e : ShellEdge) :
    HasDerivAt (fun t =>
      registeredExteriorTurn α (northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t)
        (.new e)+
      registeredExteriorTurn β (northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t)
        (.old e)) 0 0 := by
  have H := (actual_middle_turn_jet_fixed_shell X W (V.le.trans Y) Q u v α (.new e)).add
    (actual_middle_turn_jet_fixed_shell (X.trans W.le) V Y Q v w β (.old e))
  obtain ⟨_,s,A,B⟩ := H
  have C := (hasDerivAt_const (0:ℝ) (α (.new e)+β (.old e))).congr_of_eventuallyEq
    (actual_middle_registered_turns_cancel_near_flat X W V Y Q u v w e α β)
  have Z0 : s=0 := A.unique C
  rwa [Z0] at B

/-- Both frozen-shell affine paths really use the same five middle
length directions, because they are measured from one actual tip. -/
theorem actual_flat_middle_affine_legs_match (x m y Q : ℝ) (u v w : TipDirections)
    (i : Link) (t : ℝ) :
    referenceVaried (northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t)
      .new (.shell i) =
    referenceVaried (northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t)
      .old (.shell i) := by
  rw [reference_length_line_value,reference_length_line_value,
    ← actual_middle_flat_step_sq_initial x m Q u v,← actual_middle_flat_step_sq_initial m y Q v w,
    actual_flat_middle_variation_reads_each_length,actual_flat_middle_variation_reads_each_length]
  rfl

theorem actual_flat_middle_affine_hinge_area_matches (x m y Q : ℝ) (u v w : TipDirections)
    (e : ShellEdge) (t : ℝ) :
    registeredExteriorArea (northLine (heightRegistration x m) (actualFlatMiddleVariation x m Q u v) t)
      (.new e) =
    registeredExteriorArea (northLine (heightRegistration m y) (actualFlatMiddleVariation m y Q v w) t)
      (.old e) := by
  unfold registeredExteriorArea
  rw [RegisteredOpenHinge.base,RegisteredOpenHinge.base,RegisteredOpenHinge.edge,RegisteredOpenHinge.edge,
    actual_flat_middle_affine_legs_match,actual_flat_middle_affine_legs_match,
    varying_fixes_shell,varying_fixes_shell]

#print axioms actual_flat_middle_variation_reads_each_length
#print axioms actual_middle_flat_same_first_jet
#print axioms actual_middle_fixed_shell_angle_sum_first_derivative
#print axioms actual_flat_middle_affine_hinge_area_matches
end
end SAQG.Causal.FacetTransport
