import Release.CentreGeneratorCfc

/-! Squaring the exact bounded weighted generator gives the resolvent
polynomial on the stated spectral interval, not a cutoff approximation. -/
namespace SAQG.Release.CentreUnitaryCutoff
open ContinuousLinearMap Set
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weightedFrequencyOp_commute (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (p : ℝ) :
    weightedFrequencyOp R p * R = R * weightedFrequencyOp R p := by
  let f : ℂ→ℂ := fun w => (boundedGenerator p w.re : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp
    ((boundedGenerator_continuous p).comp Complex.continuous_re)
  change cfc f R * R = R * cfc f R
  let g : ℂ→ℂ := fun w => w
  have hg : Continuous g := continuous_id
  have hid : cfc g R = R := cfc_id' ℂ R (ha := hR.isStarNormal)
  calc
    cfc f R * R = cfc (fun w => f w * g w) R := by
      rw [cfc_mul f g R hf.continuousOn hg.continuousOn, hid]
    _ = cfc (fun w => g w * f w) R := by
      apply cfc_congr
      exact fun w _ => mul_comm (f w) (g w)
    _ = R * cfc f R := by
      rw [cfc_mul g f R hg.continuousOn hf.continuousOn, hid]

theorem weightedFrequencyOp_square (R : H→L[ℂ]H) (hR : IsSelfAdjoint R)
    (hs : spectrum ℝ R ⊆ Icc 0 1) (p : ℝ) :
    (weightedFrequencyOp R p)^2 = R + ((p:ℂ)^2-1) • R^2 := by
  let f : ℂ→ℂ := fun w => (boundedGenerator p w.re : ℂ)
  let c : ℂ := (p:ℂ)^2-1
  have hf : Continuous f := Complex.continuous_ofReal.comp
    ((boundedGenerator_continuous p).comp Complex.continuous_re)
  change (cfc f R)^2 = R+c • R^2
  calc
    _ = cfc (fun w : ℂ => (f w)^2) R :=
      (cfc_pow f 2 R hf.continuousOn hR.isStarNormal).symm
    _ = cfc (fun w : ℂ => w+c*w^2) R := by
      apply cfc_congr
      intro w hw
      have hw' : w∈(algebraMap ℝ ℂ) '' spectrum ℝ R := by
        rwa [hR.spectrumRestricts.algebraMap_image]
      obtain ⟨r,hr,rfl⟩ := hw'
      have hrr : 0 ≤ p^2*r^2+r-r^2 := by
        have hx := mul_nonneg (hs hr).1 (sub_nonneg.2 (hs hr).2)
        nlinarith [mul_nonneg (sq_nonneg p) (sq_nonneg r)]
      change ((Real.sqrt (p^2*r^2+r-r^2) : ℝ):ℂ)^2 = (r:ℂ)+((p:ℂ)^2-1)*(r:ℂ)^2
      rw [← Complex.ofReal_pow, Real.sq_sqrt hrr]
      push_cast
      ring
    _ = _ := by
      let g : ℂ → ℂ := fun w => w^2
      let k : ℂ → ℂ := fun w => c*g w
      have hg : Continuous g := continuous_id.pow 2
      have hk : Continuous k := continuous_const.mul hg
      change cfc (fun w : ℂ => w+k w) R = _
      have h₁ : cfc (fun w : ℂ => w+k w) R =
          cfc (fun w : ℂ => w) R + cfc k R :=
        cfc_add (a := R) (fun w : ℂ => w) k continuous_id.continuousOn hk.continuousOn
      have h₂ : cfc k R = c • cfc g R := cfc_const_mul c g R hg.continuousOn
      have h₃ : cfc g R = R^2 := cfc_pow_id (R := ℂ) R 2 hR.isStarNormal
      rw [h₁,h₂,h₃,cfc_id' ℂ R (ha:=hR.isStarNormal)]

#print axioms weightedFrequencyOp_commute
#print axioms weightedFrequencyOp_square
end
end SAQG.Release.CentreUnitaryCutoff
