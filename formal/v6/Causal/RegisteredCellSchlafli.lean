import Causal.ExteriorSchlafliRegroup
import Causal.MeasuredCellSchlafli

/-! The finite assembly from actual local conormal comparisons.
The witness obligations are local (pairwise metric reads and area
registration), not a statement about the sum or the Hessian. Each
actual wedge occurs as exactly two ordered complementary facet pairs. -/
namespace SAQG.Causal.FacetTransport
open Filter Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def registeredCellFrame (s : Bool×Fin 3) : Fin 5→TentVertex :=
  ![.old,.new,.shell (if s.1 then .U else .V),.shell (northEquator (s.2+1)),
    .shell (northEquator (s.2+2))]

theorem actual_cell_frame_vertices (s : Bool×Fin 3) :
    Finset.univ.image (registeredCellFrame s)=tentSimplex s.1 s.2 := by
  revert s
  decide

def registeredClosedHingeFrame : ClosedHingeIndex→(Bool×Fin 3)→Fin 5→TentVertex
  | .inl b, s =>
      ![.old,.new,.shell (starPole b),.shell (polarIn s.2),.shell (polarOut s.2)]
  | .inr h, s =>
      ![.old,.new,.shell (northEquator h),.shell (otherEquator h (decide (s.2=h+1))),
        .shell (starPole (!s.1))]

def registeredHingeFrame : AllRegisteredHinge→(Bool×Fin 3)→Fin 5→TentVertex
  | .inl i, s => registeredClosedHingeFrame i s
  | .inr h, s => h.frame s

set_option maxHeartbeats 1800000 in
theorem actual_registered_hinge_frame_labels (s : Bool×Fin 3) (h : AllRegisteredHinge) :
    h∈registeredCellHinges s →
      (∀ (i j : Fin 5), registeredHingeFrame h s i=registeredHingeFrame h s j → i=j) ∧
      Finset.univ.image (registeredHingeFrame h s)=tentSimplex s.1 s.2 ∧
      (Finset.univ.image (fun i : Fin 3 => registeredHingeFrame h s i.castSucc.castSucc))=
        (allRegisteredHinge h).vertices := by
  revert s h
  decide

theorem actual_registered_hinge_frame_permutation (s : Bool×Fin 3) (h : AllRegisteredHinge)
    (hs : h∈registeredCellHinges s) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, registeredHingeFrame h s i=registeredCellFrame s (π i) := by
  obtain ⟨inj,hI,_⟩ := actual_registered_hinge_frame_labels s h hs
  let f := registeredHingeFrame h s
  let g := registeredCellFrame s
  have images : Finset.univ.image f=Finset.univ.image g := hI.trans (actual_cell_frame_vertices s).symm
  have B (i : Fin 5) : ∃ j, g j=f i := by
    have m : f i∈Finset.univ.image f := Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩
    rw [images] at m
    obtain ⟨j,_,hj⟩ := Finset.mem_image.1 m
    exact ⟨j,hj⟩
  let p (i : Fin 5) : Fin 5 := Classical.choose (B i)
  have e (i : Fin 5) : g (p i)=f i := Classical.choose_spec (B i)
  have p_inj : Function.Injective p := by
    intro a b eq
    exact inj _ _ ((e a).symm.trans ((congrArg g eq).trans (e b)))
  have p_surj : Function.Surjective p := Finite.injective_iff_surjective.1 p_inj
  exact ⟨Equiv.ofBijective p ⟨p_inj,p_surj⟩,fun i => (e i).symm⟩

def CellPairMatches (s : Bool×Fin 3) (h : AllRegisteredHinge) (i j : Fin 5) : Prop :=
  i≠j ∧ registeredCellFrame s i∉(allRegisteredHinge h).vertices ∧
    registeredCellFrame s j∉(allRegisteredHinge h).vertices

instance decidableCellPairMatches (s : Bool×Fin 3) (h : AllRegisteredHinge) (i j : Fin 5) :
    Decidable (CellPairMatches s h i j) := by unfold CellPairMatches; infer_instance

def cellMatchingHinges (s : Bool×Fin 3) (i j : Fin 5) : Finset AllRegisteredHinge :=
  (registeredCellHinges s).filter fun h => CellPairMatches s h i j

def cellMatchingPairs (s : Bool×Fin 3) (h : AllRegisteredHinge) : Finset (Fin 5×Fin 5) :=
  Finset.univ.filter fun q => CellPairMatches s h q.1 q.2

set_option maxHeartbeats 1800000 in
theorem two_ordered_pairs_per_registered_hinge (s : Bool×Fin 3) (h : AllRegisteredHinge) :
    h∈registeredCellHinges s → (cellMatchingPairs s h).card=2 := by
  revert s h
  decide

set_option maxHeartbeats 1800000 in
theorem one_registered_hinge_per_off_diagonal_pair (s : Bool×Fin 3) (i j : Fin 5) :
    i≠j → (cellMatchingHinges s i j).card=1 := by
  revert s i j
  decide

theorem cell_pair_double_count_registered (s : Bool×Fin 3) (f : AllRegisteredHinge→ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, ∑ h ∈ cellMatchingHinges s i j,f h) =
      2*∑ h∈registeredCellHinges s,f h := by
  let F (i j : Fin 5) (h : AllRegisteredHinge) :=
    if CellPairMatches s h i j then f h else 0
  simp only [cellMatchingHinges,Finset.sum_filter]
  change (∑ i : Fin 5, ∑ j : Fin 5, ∑ h∈registeredCellHinges s, F i j h) = _
  calc
    _ = ∑ i : Fin 5, ∑ h∈registeredCellHinges s, ∑ j : Fin 5, F i j h := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ h∈registeredCellHinges s, ∑ i : Fin 5, ∑ j : Fin 5, F i j h := by rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have T : (∑ i : Fin 5, ∑ j : Fin 5, F i j h) = ∑ p : Fin 5×Fin 5, F p.1 p.2 h :=
        (Fintype.sum_prod_type (fun p : Fin 5×Fin 5 => F p.1 p.2 h)).symm
      rw [T]
      change (∑ p : Fin 5×Fin 5, if CellPairMatches s h p.1 p.2 then f h else 0) = 2*f h
      rw [← Finset.sum_filter]
      change (∑ _ ∈ cellMatchingPairs s h, f h)=2*f h
      rw [Finset.sum_const,two_ordered_pairs_per_registered_hinge s h hh,nsmul_eq_mul]
      norm_num

def registeredCellEdgeGram (d : NorthLengthVariation) (s : Bool×Fin 3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => apexGram (referenceVaried d) (registeredCellFrame s 0)
    (registeredCellFrame s i.succ) (registeredCellFrame s j.succ)

def registeredCellPoleGramPath (d : NorthLengthVariation) (s : Bool×Fin 3) (t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  registeredCellEdgeGram (northLine d northPoleImpulse t) s

structure RegisteredCellConormalWitness (d : NorthLengthVariation) (s : Bool×Fin 3) where
  dM : Fin 5→Fin 5→ℝ
  timelike : ∀ i, barycentricConormalGram (registeredCellPoleGramPath d s 0) i i<0
  conormal_gram_differentiable : ∀ i j, HasDerivAt
    (fun t => barycentricConormalGram (registeredCellPoleGramPath d s t) i j) (dM i j) 0
  localMetrics : MeasuredCellAnglePath (registeredCellPoleGramPath d s) 0
  areas : ∀ i j h, h∈cellMatchingHinges s i j →
    √(localMetrics.tangentDet i j)/2=allRegisteredArea d h
  angles : ∀ i j h, h∈cellMatchingHinges s i j →
    (fun t => canonicalGramTurn (localMetrics.u i j t) (localMetrics.v i j t) (localMetrics.g i j t))
      =ᶠ[𝓝 0] fun t => allRegisteredAngle (northLine d northPoleImpulse t) h s

/-- Per-cell cancellation follows from true conormal closure once the
local metric records are shown to be re-reads of this same cell. -/
theorem actual_cell_schlafli_of_registered_conormals (d : NorthLengthVariation) (s : Bool×Fin 3)
    (A : RegisteredCellConormalWitness d s) :
    actualCellPoleAngularWork d s=0 := by
  have E (i j : Fin 5) : A.localMetrics.work i j =
      ∑ h∈cellMatchingHinges s i j, allRegisteredArea d h*allRegisteredAnglePole d h s := by
    by_cases he : i=j
    · subst j
      simp [MeasuredCellAnglePath.work,cellMatchingHinges,CellPairMatches]
    · obtain ⟨h,hh⟩ := Finset.card_eq_one.1 (one_registered_hinge_per_off_diagonal_pair s i j he)
      have hm : h∈cellMatchingHinges s i j := by rw [hh]; exact Finset.mem_singleton_self _
      rw [MeasuredCellAnglePath.work,ite_eq_right he,hh,Finset.sum_singleton,A.areas i j h hm]
      exact congrArg (allRegisteredArea d h*·) (A.angles i j h hm).deriv_eq
  have H := measured_cell_schlafli (registeredCellPoleGramPath d s) A.dM 0
    A.timelike A.conormal_gram_differentiable A.localMetrics
  simp_rw [E] at H
  rw [cell_pair_double_count_registered s] at H
  unfold actualCellPoleAngularWork
  exact (mul_eq_zero.mp H).resolve_left (by norm_num)

theorem real_full_angular_residual_zero_of_registered_conormals
    (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ) (d : NorthLengthVariation)
    (C : ClosedBranchAt d) (B : ExteriorBranchAt d)
    (A : ∀ s, Nonempty (RegisteredCellConormalWitness d s)) :
    fullPoleAngularResidual charge (registeredExteriorAction charge anchor) d=0 := by
  rw [actual_full_angular_residual_regroup charge anchor d C B]
  have H (s : Bool×Fin 3) : actualCellPoleAngularWork d s=0 :=
    (A s).elim (actual_cell_schlafli_of_registered_conormals d s)
  simp only [H,Finset.sum_const_zero,mul_zero]

/-- The minimum outstanding registration is local conormal read
consistency on a neighborhood, not an assumed zero angular residual.
Once that geometry is supplied, the actual anchored action's pole
Hessian is exactly the five computed closed-star rows. -/
theorem real_anchored_reference_pole_hessian_of_registered_conormals
    (charge : ℝ) (anchor : RegisteredOpenHinge→ℝ) (v : NorthLengthVariation)
    (A : ∀ᶠ d : NorthLengthVariation in 𝓝 0, ∀ s, Nonempty (RegisteredCellConormalWitness d s)) :
    lengthDirectional (fullPoleGradientWithExterior charge (registeredExteriorAction charge anchor)) 0 v =
      closedReferencePoleRow charge v := by
  obtain ⟨S,ho,h0,hS⟩ := actual_open_and_interior_common_neighborhood
  have B : ∀ᶠ d in 𝓝 (0:NorthLengthVariation), d∈S := ho.mem_nhds h0
  have E : fullPoleAngularResidual charge (registeredExteriorAction charge anchor) =ᶠ[𝓝 0]
      (fun _ : NorthLengthVariation => (0:ℝ)) := by
    filter_upwards [A,B] with d hA hd
    obtain ⟨c,e⟩ := hS d hd
    exact real_full_angular_residual_zero_of_registered_conormals charge anchor d c e hA
  have R := actual_total_registered_reference_hessian charge anchor v
  have Z : fderiv ℝ (fun _ : NorthLengthVariation => (0:ℝ)) = 0 :=
    fderiv_const (𝕜:=ℝ) (E:=NorthLengthVariation) 0
  rw [R,lengthDirectional,E.fderiv_eq,Z]
  change closedReferencePoleRow charge v+0=closedReferencePoleRow charge v
  exact add_zero _

#print axioms two_ordered_pairs_per_registered_hinge
#print axioms actual_cell_schlafli_of_registered_conormals
#print axioms real_anchored_reference_pole_hessian_of_registered_conormals
end
end SAQG.Causal.FacetTransport
