import Release.DeSitterSpatialCertificate

/-! Genuine integrability of the spatial Klein–Gordon Green responses
against the physical compact-resolvent centre mass law on the same
de Sitter slab. The Fourier p-space L¹ majorant is independent of mass;
no hidden spectral density or finite mass moment is required. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set MinkowskiSphere CentreFibreMeasure
open scoped FourierTransform Real
noncomputable section
set_option maxHeartbeats 1500000

theorem spatialMode_norm (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (f : Space3→ℂ) (hF : Integrable (𝓕 f))
    (t m C : ℝ) (h : ∀ p, ‖slabModeGreen U (frequency p) m t‖≤C) (x : Space3) :
    ‖massiveSpatial U m f t x‖≤ C*∫ p, ‖𝓕 f p‖ := by
  rw [massiveSpatial,Real.fourierInv_eq',← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (hF.norm.const_mul C) ?_)
  exact ae_of_all _ fun p=>by
    change ‖planeChar p x*(((slabModeGreen U (frequency p) m t:ℝ):ℂ)*𝓕 f p)‖≤_
    simp only [norm_mul,norm_planeChar,one_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (h p) (norm_nonneg _)

theorem spatialMode_mass_continuousClipped (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (hU : Continuous U)
    (f : Space3→ℂ) (hF : Integrable (𝓕 f)) (t C : ℝ)
    (h : ∀ p m, 0≤m → ‖slabModeGreen U (frequency p) m t‖≤C) (x : Space3) :
    Continuous (fun m : ℝ => massiveSpatial U (max m 0) f t x) := by
  let g (m : ℝ) (p : Space3) : ℂ := planeChar p x*((slabModeGreen U (frequency p) (max m 0) t:ℝ):ℂ)*𝓕 f p
  have he (m : ℝ) : massiveSpatial U (max m 0) f t x = ∫ p, g m p := by
    rw [massiveSpatial,Real.fourierInv_eq']
    congr 1
    funext p
    simp only [g,planeChar,smul_eq_mul,mul_assoc]
  simp_rw [he]
  have hg (m : ℝ) : Continuous (fun p : Space3 => slabModeGreen U (frequency p) (max m 0) t) := by
    by_cases ht : 0≤t
    · simp only [slabModeGreen,ite_eq_left ht]
      apply Continuous.div_const
      exact hU.fst.comp (by unfold frequency; fun_prop)
    · simp only [slabModeGreen,ht,ite_false]
      exact continuous_const
  have hg' (p : Space3) : Continuous (fun m : ℝ => slabModeGreen U (frequency p) (max m 0) t) := by
    by_cases ht : 0≤t
    · simp only [slabModeGreen,ite_eq_left ht]
      apply Continuous.div_const
      exact hU.fst.comp ((continuous_const.prodMk (continuous_id.max continuous_const)).prodMk continuous_const)
    · simp only [slabModeGreen,ht,ite_false]
      exact continuous_const
  have hp : Continuous (fun p : Space3 => planeChar p x) := by unfold planeChar; fun_prop
  refine continuous_of_dominated (bound := fun p=>C*‖𝓕 f p‖) ?_ ?_ (hF.norm.const_mul C) ?_
  · intro m
    exact (hp.mul (Complex.continuous_ofReal.comp (hg m))).aestronglyMeasurable.mul hF.aestronglyMeasurable
  · intro m
    exact ae_of_all _ fun p=>by
      dsimp only [g]
      rw [norm_mul,norm_mul,norm_planeChar,one_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (h p _ (le_max_right _ _)) (norm_nonneg _)
  · exact ae_of_all _ fun p =>
      (continuous_const.mul (Complex.continuous_ofReal.comp (hg' p))).mul continuous_const

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem centreDeSitterSpatial_integrable (T : ℝ)
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (hRspec : spectrum ℝ R ⊆ Icc 0 1)
    (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (hU : Continuous U)
    (hGreen : ∀ p m, 0≤m → spatialCertificateMode U T p m)
    (f : Space3→ℂ) (hF : Integrable (𝓕 f)) (u : H)
    (t : ℝ) (ht : t∈Icc (0:ℝ) T) (x : Space3) :
    let C := Real.sqrt (Real.exp ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t))
    Integrable (fun r => compactGreen R (fun m z => massiveSpatial U m f z.1 z.2) r (t,x))
      (vectorMeasure R hR u) ∧
      ‖centreDeSitterSpatial R hR U f u (t,x)‖ ≤ ‖u‖^2*(C*∫ p, ‖𝓕 f p‖) := by
  intro C
  have h (p : Space3) (m : ℝ) (hm : 0≤m) : ‖slabModeGreen U (frequency p) m t‖≤C := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Real.exp_pos _).le]
    exact (hGreen _ _ hm).2.1 t ht
  let g : ℝ→ℝ×Space3→ℂ := fun m z => massiveSpatial U m f z.1 z.2
  have hmeas : Measurable (fun r => compactGreen R g r (t,x)) := by
    have hM : Measurable (fun r : spectrum ℝ R => (r:ℝ)⁻¹-1) :=
      measurable_subtypeVal.inv.sub measurable_const
    have hG := (spatialMode_mass_continuousClipped U hU f hF t C h x).measurable
    have hh : Measurable (fun r : spectrum ℝ R => if 0<(r:ℝ)
        then massiveSpatial U (max ((r:ℝ)⁻¹-1) 0) f t x else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_subtypeVal) (hG.comp hM) measurable_const
    convert hh using 1
    funext r
    by_cases hr : 0<(r:ℝ)
    · simp [compactGreen,g,hr,max_eq_left (compact_coordinate_nonneg R hRspec r hr)]
    · simp [compactGreen,hr]
  exact geometricVectorGreen_bound R hR hRspec g u (t,x) _
    (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun _=>norm_nonneg _)))
    hmeas.aestronglyMeasurable (fun m hm => spatialMode_norm U f hF t m C (fun p=>h p m hm) x)

#print axioms spatialMode_mass_continuousClipped
#print axioms centreDeSitterSpatial_integrable
end
end SAQG.Release.ConformalScalarKG
