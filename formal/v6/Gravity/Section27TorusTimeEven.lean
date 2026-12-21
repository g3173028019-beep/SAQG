import Gravity.Section27TorusTimeOpen
import Mathlib.Algebra.Group.EvenFunction

/-! Spatial reflection of the same canonical open-time Poisson inverse.
The true second Fréchet derivative acquires `(-1)^2`, so both normalized
coordinate coefficients stay unchanged. -/
namespace SAQG.Gravity.Section27Fourier
open Function Set
open scoped ContDiff
noncomputable section

theorem rectangularLap_spatial_reflection (L : Plane) (U : Plane→ℝ)
    (H : ContDiff ℝ 2 U) (x : Plane) :
    rectangularLap L (fun y=>U (-y)) x = rectangularLap L U (-x) := by
  have E := congrFun (iteratedFDeriv_comp_const_smul (-1 : ℝ) H) x
  have E' : iteratedFDeriv ℝ 2 (fun y=>U (-y)) x = iteratedFDeriv ℝ 2 U (-x) := by
    simpa only [neg_one_smul,neg_sq,one_pow,one_smul] using E
  unfold rectangularLap
  rw [E']

def spatialEvenPart (U : Plane→ℝ) (x : Plane) : ℝ :=
  (1/2 : ℝ) • (U x + U (-x))

theorem spatialEvenPart_even (U : Plane→ℝ) : Function.Even (spatialEvenPart U) := by
  intro x
  simp only [spatialEvenPart,neg_neg,add_comm]

theorem spatialEvenPart_periodic (U : Plane→ℝ) (P : LatticePeriodic U) :
    LatticePeriodic (spatialEvenPart U) := by
  intro k x
  have E : lattice (-k) = - lattice k := by
    funext i
    simp [lattice]
  unfold spatialEvenPart
  rw [P k x,neg_add,← E,P (-k) (-x)]

theorem spatialEvenPart_smooth (U : Plane→ℝ) (H : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (spatialEvenPart U) :=
  (H.add (H.comp contDiff_id.neg)).const_smul (1/2 : ℝ)

theorem rectangularLap_spatialEvenPart (L : Plane) (U : Plane→ℝ)
    (H : ContDiff ℝ 2 U) (x : Plane) :
    rectangularLap L (spatialEvenPart U) x =
      (1/2 : ℝ) • (rectangularLap L U x + rectangularLap L U (-x)) := by
  let V : Plane→ℝ := fun y=>U (-y)
  have HV : ContDiff ℝ 2 V := H.comp contDiff_id.neg
  have E : spatialEvenPart U = (1/2 : ℝ) • (U+V) := rfl
  rw [E]
  unfold rectangularLap
  have A : iteratedFDeriv ℝ 2 ((1/2 : ℝ) • (U+V)) x =
      (1/2 : ℝ) • iteratedFDeriv ℝ 2 (U+V) x :=
    iteratedFDeriv_const_smul_apply (f:=U+V) (H.add HV).contDiffAt
  have B : iteratedFDeriv ℝ 2 (U+V) x =
      iteratedFDeriv ℝ 2 U x + iteratedFDeriv ℝ 2 V x :=
    iteratedFDeriv_add_apply H.contDiffAt HV.contDiffAt
  rw [A,map_smul,B,map_add]
  change (1/2 : ℝ) • (rectangularLap L U x + rectangularLap L V x) = _
  rw [show rectangularLap L V x = rectangularLap L U (-x) from
    rectangularLap_spatial_reflection L U H x]
  rfl

/-- Apply the spatial even projection to the single canonical solution;
no separate solution is chosen on any time slice. -/
def canonicalEvenRealTimeSolution (F : SpaceTime→ℝ) (L : Plane) (p : SpaceTime) : ℝ :=
  spatialEvenPart (fun x=>canonicalRealTimeSolution F L (p.1,x)) p.2

/-- For a spatially even source, reflection preserves the actual scaled equation
on every slice and the same symmetrized Fourier solution remains jointly smooth
on the original open time domain. -/
theorem actual_even_real_timeRectangularPoisson_of_Haar (F : SpaceTime→ℝ)
    (I : Set ℝ) (Iopen : IsOpen I) (H : ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set Plane)))
    (P : ∀ t∈I, LatticePeriodic (fun x=>F (t,x)))
    (Z : ∀ t∈I, meanReal (fun x=>F (t,x))=0)
    (E : ∀ t∈I, Function.Even (fun x=>F (t,x))) (L : Plane) (Lpos : ∀ i,0<L i) :
    let U := canonicalEvenRealTimeSolution F L
    ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) ∧
      ∀ t∈I, LatticePeriodic (fun x=>U (t,x)) ∧ ContDiff ℝ ∞ (fun x=>U (t,x)) ∧
        Function.Even (fun x=>U (t,x)) ∧ ∀ x, rectangularLap L (fun y=>U (t,y)) x=F (t,x) := by
  let U := canonicalRealTimeSolution F L
  obtain ⟨S,T⟩ := actual_real_timeRectangularPoisson_of_Haar F I Iopen H P Z L Lpos
  change ContDiffOn ℝ ∞ U (I ×ˢ (univ : Set Plane)) at S
  refine ⟨?_,fun t tI=>?_⟩
  · let R : SpaceTime→SpaceTime := fun p=>(p.1,-p.2)
    have RS : ContDiff ℝ ∞ R := contDiff_fst.prodMk contDiff_snd.neg
    have RR : MapsTo R (I ×ˢ (univ : Set Plane)) (I ×ˢ (univ : Set Plane)) :=
      fun _ h=>⟨h.1,mem_univ _⟩
    have SR := S.comp RS.contDiffOn RR
    exact (S.add SR).const_smul (1/2 : ℝ)
  · obtain ⟨UP,US,UF⟩ := T t tI
    let u : Plane→ℝ := fun x=>U (t,x)
    change LatticePeriodic (spatialEvenPart u) ∧ ContDiff ℝ ∞ (spatialEvenPart u) ∧
      Function.Even (spatialEvenPart u) ∧ ∀ x, rectangularLap L (spatialEvenPart u) x=F (t,x)
    refine ⟨spatialEvenPart_periodic u UP,spatialEvenPart_smooth u US,spatialEvenPart_even u,?_⟩
    intro x
    rw [rectangularLap_spatialEvenPart L u (US.of_le (by simp))]
    change (1/2 : ℝ) • (rectangularLap L (fun y=>U (t,y)) x +
      rectangularLap L (fun y=>U (t,y)) (-x)) = F (t,x)
    rw [UF x,UF (-x),show F (t,-x)=F (t,x) from E t tI x,smul_eq_mul]
    ring

#print axioms rectangularLap_spatial_reflection
#print axioms spatialEvenPart_even
#print axioms spatialEvenPart_periodic
#print axioms spatialEvenPart_smooth
#print axioms rectangularLap_spatialEvenPart
#print axioms actual_even_real_timeRectangularPoisson_of_Haar

end
end SAQG.Gravity.Section27Fourier
