import Gravity.Section27PillowFourierInput
import Gravity.Section27TorusFourierPoisson

/-! The genuine two-sheet annular example has a globally smooth even periodic
solution upstairs, from the literal zero physical mean and periods 32, 32. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000

def pillowPeriods : Plane := fun _ => 32

def pillowEvenPart (U : Plane → ℝ) : Plane → ℝ :=
  (1/2:ℝ) • (U + fun x => U (-x))

theorem pillow_even_part_periodic (U : Plane → ℝ) (P : LatticePeriodic U) :
    LatticePeriodic (pillowEvenPart U) := by
  intro k x
  have K : -(x+lattice k) = -x+lattice (-k) := by
    funext i
    change -(x i + (k i:ℝ)) = -x i + ((-k i:ℤ):ℝ)
    push_cast
    ring
  change (1/2:ℝ) * (U (x+lattice k) + U (-(x+lattice k))) =
    (1/2:ℝ) * (U x + U (-x))
  rw [P k x,K,P (-k) (-x)]

theorem pillow_even_part_smooth (U : Plane → ℝ) (H : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (pillowEvenPart U) := by
  change ContDiff ℝ ∞ (fun x => (1/2:ℝ) • (U x+U (-x)))
  exact (H.add (H.comp contDiff_id.neg)).const_smul (1/2:ℝ)

theorem pillow_even_part_even (U : Plane→ℝ) (x : Plane) :
    pillowEvenPart U (-x) = pillowEvenPart U x := by
  change (1/2:ℝ) * (U (-x)+U (-(-x)))=(1/2:ℝ)*(U x+U (-x))
  rw [neg_neg,add_comm (U (-x)) (U x)]

theorem pillow_even_part_laplacian (L : Plane) (U : Plane→ℝ) (H : ContDiff ℝ 2 U)
    (x : Plane) :
    rectangularLap L (pillowEvenPart U) x =
      (1/2:ℝ)*(rectangularLap L U x + rectangularLap L U (-x)) := by
  let N := fun y : Plane=>U (-y)
  have HC : ContDiff ℝ 2 N := H.comp contDiff_id.neg
  have D := iteratedFDeriv_comp_const_smul (-1:ℝ) H
  have DN : iteratedFDeriv ℝ 2 N x = iteratedFDeriv ℝ 2 U (-x) := by
    simpa only [N,neg_one_smul,even_two.neg_pow,one_pow,one_smul] using congrFun D x
  change laplaceRead L (iteratedFDeriv ℝ 2 (fun y => (1/2:ℝ) • (U y+N y)) x) = _
  rw [iteratedFDeriv_const_smul_apply' (H.add HC).contDiffAt]
  have Add : iteratedFDeriv ℝ 2 (fun y=>U y+N y) x =
      iteratedFDeriv ℝ 2 U x + iteratedFDeriv ℝ 2 N x :=
    iteratedFDeriv_add_apply H.contDiffAt HC.contDiffAt
  rw [Add,DN,map_smul,map_add]
  rfl

/-- The same physical quiet-mean source has a true real C∞ solution; the
quotient symmetry is imposed by averaging this actual solution, not by
assuming evenness of an unspecified inverse. -/
theorem actual_annular_pillow_even_fourier_solution (F : ℝ) (v : Bool×Bool) (u : ℝ) :
    ∃ U : Plane → ℝ, LatticePeriodic U ∧ ContDiff ℝ ∞ U ∧
      (∀ x, U (-x)=U x) ∧
      ∀ x, rectangularLap pillowPeriods U x=originalAnnularFourierSource F v u x := by
  let q := originalAnnularFourierSource F v u
  have Z := original_annular_fourier_source_zero F v u
  obtain ⟨U,P,H,E⟩ := actual_real_rectangular_poisson_solution q
    (original_annular_fourier_source_periodic F v u)
    (original_annular_fourier_source_smooth F v u) pillowPeriods
    (by intro i; norm_num [pillowPeriods]) Z
  refine ⟨pillowEvenPart U,pillow_even_part_periodic U P,pillow_even_part_smooth U H,
    pillow_even_part_even U,fun x=>?_⟩
  rw [pillow_even_part_laplacian _ _ (H.of_le (by simp)) x,E,E]
  change (1/2:ℝ)*(q x+q (-x)) = q x
  have QE : q (-x)=q x := original_annular_fourier_source_even F v u x
  rw [QE]
  ring

#print axioms pillow_even_part_periodic
#print axioms pillow_even_part_smooth
#print axioms pillow_even_part_even
#print axioms pillow_even_part_laplacian
#print axioms actual_annular_pillow_even_fourier_solution
end
end SAQG.Full.Gravity.ProductScreen

