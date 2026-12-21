import Dynamics.Section31MatterCurvature
import Dynamics.MovingShearEdgeJet

/-! Same source exact loaded eigenweight spectral sum from the original
centered §30 chart, now linked to the actual §31 ordinary derivative
on the interior. The physical bare endpoint has its right derivative. -/
namespace SAQG.Full.Dynamics.Section31
open SAQG.Quantum SAQG.Release.MeasuredFirstBranch
open SAQG.Full.Dynamics.LoadedSecular SAQG.Full.Dynamics.LowestLoadedRayleigh
open MovingShearCentred MovingShearEdgeJet
open Set Filter
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def measuredCurvatureSum (S : SpectralPort ι) (c : ℝ) (C : 0≤c) : ℝ :=
  let P := loadedPort S c C
  let k := firstIndex S c C
  (-2)*P.p k*(∑ i∈Finset.univ.erase k,P.p i/(P.mass i-P.mass k))

theorem actual_matter_spectral_sum_right
    (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) (C : 0≤c)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    HasDerivWithinAt (actualMatterSlope S B) (measuredCurvatureSum S c C) (Ici c) c ∧
      measuredCurvatureSum S c C<0 := by
  have D := original_lowest_projector_curvature S B c C hv hDist
  have Q : measuredCurvatureSum S c C =
      -2*chartWeight S B c*higherReturn S c C 0 := by
    unfold measuredCurvatureSum higherReturn
    rw [chartWeight_eq S B c C hv hDist,lowest_eq S c C]
    simp only [sub_zero]
  rw [Q]
  exact D

theorem actual_matter_spectral_sum_interior
    (S : SpectralPort ι) (B : BaseFirstTwo S) (c : ℝ) (C : 0<c)
    (hv : ∀ i,0<S.w i) (hDist : Function.Injective (baseGap S)) :
    HasDerivAt (actualMatterSlope S B) (measuredCurvatureSum S c C.le) c ∧
      measuredCurvatureSum S c C.le<0 := by
  have R := actual_matter_spectral_sum_right S B c C.le hv hDist
  have D := actual_rank_one_matter_curvature S B c C hv hDist
  have U := uniqueDiffWithinAt_Ici c
  have E := (D.2.1.hasDerivWithinAt.derivWithin U).symm.trans (R.1.derivWithin U)
  exact ⟨E ▸ D.2.1,R.2⟩

#print axioms actual_matter_spectral_sum_right
#print axioms actual_matter_spectral_sum_interior

end
end SAQG.Full.Dynamics.Section31
