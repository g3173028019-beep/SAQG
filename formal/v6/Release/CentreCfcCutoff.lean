import Release.CentreUnitaryCutoff
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Lift the actual scalar cutoff phase to the bounded centre resolvent.
The key estimate is uniform after multiplication by R. -/
namespace SAQG.Release.CentreUnitaryCutoff
open ContinuousLinearMap Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def film (p ε t : ℝ) (z : ℂ) : ℂ := cutoffPhase p ε t z.re

theorem film_continuous (p ε t : ℝ) (hε : 0<ε) : Continuous (film p ε t) :=
  (cutoffPhase_continuous p ε t hε).comp Complex.continuous_re

def cutoffEvolution (R : H→L[ℂ]H) (p ε t : ℝ) : H→L[ℂ]H :=
  cfc (film p ε t) R

theorem cutoffEvolution_norm_le (R : H→L[ℂ]H) (p ε t : ℝ) :
    ‖cutoffEvolution R p ε t‖≤1 :=
  norm_cfc_le zero_le_one (fun z _ => le_of_eq (cutoffPhase_norm p ε t z.re))

theorem cutoffEvolution_zero (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (p ε : ℝ) :
    cutoffEvolution R p ε 0=1 := by
  have h : film p ε 0=(1 : ℂ→ℂ) := funext fun z => cutoffPhase_zero p ε z.re
  rw [cutoffEvolution,h]
  exact cfc_one (R:=ℂ) (a:=R) (ha:=hR.isStarNormal)

theorem cutoffEvolution_group (R : H→L[ℂ]H) (p ε t s : ℝ) (hε : 0<ε) :
    cutoffEvolution R p ε (t+s)=cutoffEvolution R p ε t*cutoffEvolution R p ε s := by
  simp only [cutoffEvolution]
  rw [←cfc_mul _ _ R (film_continuous p ε t hε).continuousOn
    (film_continuous p ε s hε).continuousOn]
  exact cfc_congr (fun z _ => cutoffPhase_add p ε t s z.re)

theorem cutoffEvolution_weighted (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (p ε δ t : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ‖(cutoffEvolution R p ε t-cutoffEvolution R p δ t)*R‖ ≤ 2*max ε δ := by
  let f := film p ε t
  let g := film p δ t
  let k : ℂ→ℂ := fun z => (f z-g z)*z
  have hf : ContinuousOn f (spectrum ℂ R) := (film_continuous p ε t hε).continuousOn
  have hg : ContinuousOn g (spectrum ℂ R) := (film_continuous p δ t hδ).continuousOn
  have E : cfc k R=(cutoffEvolution R p ε t-cutoffEvolution R p δ t)*R := by
    change cfc (fun z : ℂ => (f z-g z)*z) R = _
    rw [cfc_mul (fun z : ℂ => f z-g z) (fun z : ℂ => z) R (hf.sub hg) continuous_id.continuousOn,
      cfc_sub f g R hf hg,cfc_id' ℂ R (ha:=hR.isStarNormal)]
    rfl
  rw [←E]
  apply norm_cfc_le (by positivity)
  intro z hz
  have HZ : z∈(algebraMap ℝ ℂ) '' spectrum ℝ R := by
    rwa [hR.spectrumRestricts.algebraMap_image]
  obtain ⟨r,hr,rfl⟩ := HZ
  have h₀ := (hs hr).1
  change ‖(cutoffPhase p ε t ((r:ℂ).re)-cutoffPhase p δ t ((r:ℂ).re))*(r:ℂ)‖≤_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h₀,Complex.ofReal_re,mul_comm]
  exact weighted_cutoffPhase_difference p ε δ t r hε hδ h₀

#print axioms cutoffEvolution_norm_le
#print axioms cutoffEvolution_group
#print axioms cutoffEvolution_weighted
end
end SAQG.Release.CentreUnitaryCutoff
