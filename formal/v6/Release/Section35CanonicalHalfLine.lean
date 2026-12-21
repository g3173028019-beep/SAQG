import Release.Section35CanonicalL2
import Release.ActualIncomingPair

/-! Restrict to the literal incident Hilbert measure. Zero extension is
only an intermediate way to apply Lebesgue differentiation; it cannot
change the measured overlap or running q on nonnegative masses. -/
namespace SAQG.Release.Canonical
open MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval
noncomputable section
set_option maxHeartbeats 950000

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem original_canonical_halfline_all_square_integrable
    (χ : ℝ) (v g : ℝ → G) (hχ : 0 ≤ χ)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hvi : IntegrableOn (fun t => ‖v t‖^2) (Ioi 0))
    (hgi : IntegrableOn (fun t => ‖g t‖^2) (Ioi 0))
    (hκ : 0<1-χ*(∫ t in Ioi (0:ℝ), ‖v t‖^2)) :
    let q := incidentQ χ v
    let R := incidentTail v g
    IntegrableOn (fun t => ‖releaseValue χ q R v g t‖^2) (Ioi 0) ∧
    (∫ t in Ioi 0, ‖releaseValue χ q R v g t‖^2) =
      (∫ t in Ioi 0, ‖g t‖^2) - χ*Complex.normSq (R 0) := by
  intro q R
  let V := (Ioi (0:ℝ)).indicator v
  let G₀ := (Ioi (0:ℝ)).indicator g
  have hVm : AEStronglyMeasurable V volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hv
  have hGm : AEStronglyMeasurable G₀ volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hg
  have hVi : Integrable (fun t => ‖V t‖^2) := by
    have hI := hvi.integrable_indicator measurableSet_Ioi
    refine hI.congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi (0:ℝ) <;> simp [V,ht]
  have hGi : Integrable (fun t => ‖G₀ t‖^2) := by
    have hI := hgi.integrable_indicator measurableSet_Ioi
    refine hI.congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi (0:ℝ) <;> simp [G₀,ht]
  have hB : (∫ t in Ioi (0:ℝ), ‖V t‖^2)=(∫ t in Ioi (0:ℝ), ‖v t‖^2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp [V,ht])
  have hBg : (∫ t in Ioi (0:ℝ), ‖G₀ t‖^2)=(∫ t in Ioi (0:ℝ), ‖g t‖^2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp [G₀,ht])
  have hBq (s : ℝ) (hs : 0≤s) : incidentQ χ V s=q s := by
    unfold q incidentQ
    rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
      show ‖V t‖^2=‖v t‖^2 by simp [V,show t∈Ioi (0:ℝ) from ht.1])]
  have hBr (s : ℝ) (hs : 0≤s) : incidentTail V G₀ s=R s := by
    unfold R incidentTail
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : t∈Ioi (0:ℝ) := hs.trans_lt ht
    simp [V,G₀,ht']
  obtain ⟨hi,he⟩ := actual_canonical_l2_identity χ V G₀ hχ hVm hGm hVi hGi (by rw [hB]; exact hκ)
  have hX : (fun s => ‖releaseValue χ (incidentQ χ V) (incidentTail V G₀) V G₀ s‖^2)
      =ᵐ[volume.restrict (Ioi 0)] fun s => ‖releaseValue χ q R v g s‖^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with s hs
    have hs' : 0≤s := (mem_Ioi.mp hs).le
    simp [releaseValue,hBq s hs',hBr s hs',V,G₀,hs]
  exact ⟨hi.congr hX, (integral_congr_ae hX).symm.trans (by
    rw [hBg,hBr 0 le_rfl] at he
    exact he)⟩

#print axioms original_canonical_halfline_all_square_integrable
end
end SAQG.Release.Canonical
