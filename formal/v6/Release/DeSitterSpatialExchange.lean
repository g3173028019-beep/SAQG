import Release.DeSitterSpatialSpectral

/-! The actual compact-resolvent centre direct integral may be exchanged
with inverse spatial Fourier transformation on the proved de Sitter
slab. Uses the same vector measure, not a replacement density or an
a priori mass cutoff. -/
namespace SAQG.Release.ConformalScalarKG
open MeasureTheory Set MinkowskiSphere CentreFibreMeasure RetardedDirectIntegral
open scoped FourierTransform Real
noncomputable section
set_option maxHeartbeats 800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def compactSlabMode (R : H→L[ℂ]H) (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (t : ℝ)
    (r : spectrum ℝ R) (p : Space3) : ℝ :=
  if 0<(r:ℝ) then slabModeGreen U (frequency p) ((r:ℝ)⁻¹-1) t else 0

omit [CompleteSpace H] in
private theorem measurable_compactSlabMode (R : H→L[ℂ]H)
    (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (hU : Continuous U) (t : ℝ) :
    Measurable (fun z : spectrum ℝ R × Space3 => compactSlabMode R U t z.1 z.2) := by
  unfold compactSlabMode
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_subtypeVal.comp measurable_fst))
  · by_cases ht : 0≤t
    · simp only [slabModeGreen,ite_eq_left ht]
      apply Measurable.div_const
      have hf : Continuous (fun p : Space3 => frequency p) := by unfold frequency; fun_prop
      have hr : Measurable (fun z : spectrum ℝ R × Space3 => (z.1:ℝ)⁻¹-1) :=
        ((measurable_subtypeVal.comp measurable_fst).inv).sub measurable_const
      exact hU.fst.measurable.comp ((hf.measurable.comp measurable_snd).prodMk hr |>.prodMk measurable_const)
    · simp only [slabModeGreen,ht,ite_false]
      exact measurable_const
  · exact measurable_const

theorem centreDeSitterSpatial_fourier_exchange (T : ℝ)
    (R : H→L[ℂ]H) (hR : IsSelfAdjoint R) (hRspec : spectrum ℝ R ⊆ Icc 0 1)
    (U : ((ℝ×ℝ)×ℝ)→ℝ×ℝ) (hU : Continuous U)
    (hGreen : ∀ p m, 0≤m → spatialCertificateMode U T p m)
    (f : Space3→ℂ) (hF : Integrable (𝓕 f)) (u : H) (t : ℝ) (ht : t∈Icc (0:ℝ) T)
    (x : Space3) :
    centreDeSitterSpatial R hR U f u (t,x) =
      𝓕⁻ (fun p => ((∫ r, compactSlabMode R U t r p ∂vectorMeasure R hR u : ℝ):ℂ)*𝓕 f p) x := by
  let μ := vectorMeasure R hR u
  let F := 𝓕 f
  let C := Real.sqrt (Real.exp ((1+2*(deSitterScale T)^2+2*deSitterScale T)*t))
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hB (r : spectrum ℝ R) (p : Space3) : ‖compactSlabMode R U t r p‖≤C := by
    by_cases hr : 0<(r:ℝ)
    · simp only [compactSlabMode,ite_eq_left hr]
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
      rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Real.exp_pos _).le]
      exact (hGreen _ _ (compact_coordinate_nonneg R hRspec r hr)).2.1 t ht
    · simp [compactSlabMode,hr,C,Real.sqrt_nonneg]
  let J : spectrum ℝ R → Space3 → ℂ := fun r p => (compactSlabMode R U t r p:ℂ)*(planeChar p x*F p)
  have hJ : Integrable (fun z : spectrum ℝ R × Space3 => J z.1 z.2) (μ.prod volume) := by
    have hp : Continuous (fun z : spectrum ℝ R × Space3 => planeChar z.2 x) := by unfold planeChar; fun_prop
    apply ((hF.comp_snd μ).norm.const_mul C).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp
        (measurable_compactSlabMode R U hU t)).aestronglyMeasurable).mul
        (hp.aestronglyMeasurable.mul (hF.comp_snd μ).aestronglyMeasurable)
    · exact ae_of_all _ fun z=>by
        simp only [J,norm_mul,Complex.norm_real,norm_planeChar,one_mul]
        exact mul_le_mul_of_nonneg_right (hB z.1 z.2) (norm_nonneg _)
  rw [centreDeSitterSpatial,geometricVectorGreen,assemble,Real.fourierInv_eq']
  calc
    _ = ∫ r : spectrum ℝ R, ∫ p : Space3, J r p ∂volume ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro r
      by_cases hr : 0<(r:ℝ)
      · change compactGreen R
          (fun m (z : ℝ×Space3) => massiveSpatial U m f z.1 z.2) r (t,x) = _
        rw [compactGreen,ite_eq_left hr,massiveSpatial,Real.fourierInv_eq']
        apply integral_congr_ae
        apply ae_of_all
        intro p
        simp only [J,planeChar,F,compactSlabMode,ite_eq_left hr,smul_eq_mul]
        ring
      · simp [compactGreen,J,compactSlabMode,hr]
    _ = ∫ p : Space3, ∫ r : spectrum ℝ R, J r p ∂μ ∂volume := integral_integral_swap hJ
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change (∫ r, (compactSlabMode R U t r p:ℂ)*(planeChar p x*F p) ∂μ) =
        planeChar p x * (((∫ r, compactSlabMode R U t r p ∂μ : ℝ):ℂ)*F p)
      rw [integral_mul_const,integral_complex_ofReal]
      ring

#print axioms centreDeSitterSpatial_fourier_exchange
end
end SAQG.Release.ConformalScalarKG
