import Release.Section35CanonicalReadback
import Release.Section35CanonicalHalfLine

/-! The ψ reconstruction on the original positive incident domain. The
zero extension is auxiliary and all actual tail weights agree exactly. -/
namespace SAQG.Release.Canonical
open MeasureTheory Set
open scoped Interval InnerProductSpace
noncomputable section
set_option maxHeartbeats 670000

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem original_positive_halfline_recovers_overlap
    (χ : ℝ) (v g : ℝ→G) (hχ : 0≤χ)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hvi : IntegrableOn (fun s => ‖v s‖^2) (Ioi 0))
    (hgi : IntegrableOn (fun s => ‖g s‖^2) (Ioi 0))
    (hκ : 0<1-χ*(∫ s in Ioi (0:ℝ), ‖v s‖^2)) :
    let q := incidentQ χ v
    let R := incidentTail v g
    let X := releaseValue χ q R v g
    IntegrableOn (fun s => inner ℂ (v s) (X s)/(q s:ℂ)) (Ioi 0) ∧
      (∫ s in Ioi 0, inner ℂ (v s) (X s)/(q s:ℂ)) = R 0 := by
  intro q R X
  let V := (Ioi (0:ℝ)).indicator v
  let G₀ := (Ioi (0:ℝ)).indicator g
  have hVm : AEStronglyMeasurable V volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hv
  have hGm : AEStronglyMeasurable G₀ volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2 hg
  have hVi : Integrable (fun t => ‖V t‖^2) := by
    refine (hvi.integrable_indicator measurableSet_Ioi).congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi (0:ℝ) <;> simp [V,ht]
  have hGi : Integrable (fun t => ‖G₀ t‖^2) := by
    refine (hgi.integrable_indicator measurableSet_Ioi).congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioi (0:ℝ) <;> simp [G₀,ht]
  have hB : (∫ t in Ioi (0:ℝ), ‖V t‖^2)=(∫ t in Ioi (0:ℝ), ‖v t‖^2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp [V,ht])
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
  obtain ⟨hi,he⟩ := original_canonical_psi_readback χ V G₀ hχ hVm hGm hVi hGi
    (by rw [hB]; exact hκ) 0
  have hX : (fun s => inner ℂ (V s) (releaseValue χ (incidentQ χ V) (incidentTail V G₀) V G₀ s) /
      (incidentQ χ V s : ℂ)) =ᵐ[volume.restrict (Ioi 0)]
      (fun s => inner ℂ (v s) (X s)/(q s:ℂ)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with s hs
    have hs' : 0≤s := (mem_Ioi.mp hs).le
    simp [X,releaseValue,hBq s hs',hBr s hs',V,G₀,hs]
  refine ⟨hi.integrableOn.congr hX,(integral_congr_ae hX).symm.trans ?_⟩
  rw [hBr 0 le_rfl] at he
  simpa [incidentQ] using he

#print axioms original_positive_halfline_recovers_overlap
end
end SAQG.Release.Canonical
