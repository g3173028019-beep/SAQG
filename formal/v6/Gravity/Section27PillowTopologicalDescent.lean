import Gravity.Section27PillowFibres
import Gravity.Section27PillowEvenSolve

/-! Genuine global continuous descent under the exact deck relation.
This is a topological statement; smooth physical Poisson readback
uses the separately reparametrized cap cover, not the raw weld. -/
namespace SAQG.Full.Gravity.ProductScreen
open SAQG.Gravity.Section27Fourier
open Set Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000

local instance actualPillowT2 : T2Space FourCoreScreen :=
  (original_double_rectangle_is_sphere (a:=8) (b:=8) (by norm_num) (by norm_num)).symm.t2Space

theorem actual_pillow_flat_torus_quotient : IsQuotientMap pillowFlatTorusCover :=
  pillow_flat_torus_cover_continuous.isClosedMap.isQuotientMap
    pillow_flat_torus_cover_continuous actual_pillow_flat_torus_surjective

private theorem wrapNeg (x : Plane) : wrap (-x)= -wrap x := by
  funext i
  change ((-(x i):ℝ) : UnitAddCircle) = -((x i : ℝ) : UnitAddCircle)
  exact AddCircle.coe_neg (p:=1)

theorem actual_lattice_even_inverse_topological_descent (U : Plane→ℝ)
    (P : LatticePeriodic U) (C : Continuous U) (E : ∀ x, U (-x)=U x) :
    ∃ h : FourCoreScreen→ℝ, Continuous h ∧
      ∀ x : Plane, h (pillowFlatTorusCover (wrap x))=U x := by
  let h := fun y=>descend U ((actual_pillow_flat_torus_surjective y).choose)
  have H : h ∘ pillowFlatTorusCover = descend U := by
    funext z
    rcases (actual_pillow_flat_torus_exact_fibres _ _).1
        (actual_pillow_flat_torus_surjective (pillowFlatTorusCover z)).choose_spec with A|A
    · exact congrArg (descend U) A.symm
    · have Z : descend U (-z)=descend U z := by
        obtain ⟨x,rfl⟩ := wrap_surjective z
        rw [←wrapNeg,descend_wrap U P,descend_wrap U P,E]
      have S : (actual_pillow_flat_torus_surjective (pillowFlatTorusCover z)).choose= -z := by
        exact (neg_eq_iff_eq_neg.mp A.symm)
      exact (congrArg (descend U) S).trans Z
  refine ⟨h,actual_pillow_flat_torus_quotient.continuous_iff.2 ?_,fun x=>?_⟩
  · rw [H]
    exact continuous_descend U P C
  · exact (congrFun H (wrap x)).trans (descend_wrap U P x)

theorem actual_annular_inverse_topological_descent (F : ℝ) (v : Bool×Bool) (t : ℝ) :
    ∃ U : Plane→ℝ, LatticePeriodic U ∧ ContDiff ℝ ∞ U ∧ (∀ x, U (-x)=U x) ∧
      (∀ x, rectangularLap pillowPeriods U x=originalAnnularFourierSource F v t x) ∧
      ∃ h : FourCoreScreen→ℝ, Continuous h ∧
        ∀ x : Plane, h (pillowFlatTorusCover (wrap x))=U x := by
  obtain ⟨U,P,C,E,L⟩ := actual_annular_pillow_even_fourier_solution F v t
  exact ⟨U,P,C,E,L,actual_lattice_even_inverse_topological_descent U P C.continuous E⟩

#print axioms actual_pillow_flat_torus_quotient
#print axioms actual_lattice_even_inverse_topological_descent
#print axioms actual_annular_inverse_topological_descent
end
end SAQG.Full.Gravity.ProductScreen

