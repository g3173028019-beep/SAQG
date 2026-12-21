import Dynamics.ShearCommutingDensityMeasure
import Dynamics.MixedPairMeasure

/-! Genuine one-dimensional reduction of EACH original diagonal level:
the mass, loading, unit projected weight and full positive frequency
measure are proved identical, with the physical coefficient restored.
This permits reusing the measured one-level retarded estimate and adding
the actual L contributions, not assuming an identical mixed-port law. -/
namespace SAQG.Full.Dynamics
open Matrix MeasureTheory Set Filter ProbabilityTheory SAQG.Quantum
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 780000

def commutingOneLevel (y : ℝ) (Y : 0<y) : SpectralPort Unit where
  mass := fun _=>Real.sqrt y
  column := fun _=>1
  positive := fun _=>Real.sqrt_pos.2 Y
  unit := by simp

private theorem one_level_loaded_eigenmass (y c : ℝ) (Y : 0<y) (C : 0≤c) :
    (loadedPort (commutingOneLevel y Y) c C).mass ()=y+c := by
  let S := commutingOneLevel y Y
  let H := loadedSquaredMass S c
  let pos := loaded_posDef S c C
  let U := pos.isHermitian.eigenvectorUnitary
  let V : Matrix Unit Unit ℝ := ↑U
  have W : S.w ()=1 := by simpa using S.w_unit
  have Col : spectralColumn S ()=1 := by rw [spectralColumn,W,Real.sqrt_one]
  have Mass : (S.mass ())^2=y := Real.sq_sqrt Y.le
  have E : H=(y+c)•(1:Matrix Unit Unit ℝ) := by
    ext i j
    cases i; cases j
    simp only [H,loadedSquaredMass,Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply_eq,
      vecMulVec_apply,Matrix.one_apply_eq,smul_eq_mul]
    rw [Mass,Col]
    ring
  have Q := support_orthonormal_diagonalization H pos
  have UT : Vᵀ*V=1 := by
    unfold V
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self U
  change Vᵀ*H*V=diagonal pos.isHermitian.eigenvalues at Q
  rw [E,Matrix.mul_smul,Matrix.smul_mul,mul_one,UT] at Q
  have J := congrArg (fun A : Matrix Unit Unit ℝ=>A () ()) Q
  have R : (loadedPort S c C).mass ()=pos.isHermitian.eigenvalues () := rfl
  rw [R]
  simpa using J.symm

private theorem one_level_loaded_weight (y c : ℝ) (Y : 0<y) (C : 0≤c) :
    loadedPairWeight (commutingOneLevel y Y) c C () ()=1 := by
  have H := (loadedPort (commutingOneLevel y Y) c C).p_unit
  have E : (loadedPort (commutingOneLevel y Y) c C).p ()=1 := by simpa using H
  unfold loadedPairWeight
  rw [E,mul_one]

private theorem one_level_actual_conditional_read (y c δ : ℝ) (Y : 0<y) (C : 0≤c) (D : 0<δ)
    (G : ∀ i : Unit,δ≤(commutingOneLevel y Y).mass i^2)
    (g : ℝ→ℝ≥0∞) (Gm : Measurable g) :
    (∫⁻ s,g s ∂(loadedFixedMeasure (commutingOneLevel y Y) c δ C D G).mu)=
      ∫⁻ u,ENNReal.ofReal ((y+c)⁻¹)*g ((y+c)/parameterFraction u) ∂parameterMeasure := by
  let S := commutingOneLevel y Y
  let p := loadedPairMass S c C ()
  have T : p^2=y+c := (loadedPairMass_sq S c C ()).trans (one_level_loaded_eigenmass y c Y C)
  have E (u : ℝ) : pairParameter p p u=y+c := by unfold pairParameter mix; rw [T]; ring
  have R (u : ℝ) : pairPole p p u=(y+c)/parameterFraction u := by unfold pairPole; rw [E]
  have W (u : ℝ) : pairWeightDensity p p 1 u=ENNReal.ofReal ((y+c)⁻¹) := by
    unfold pairWeightDensity; rw [E,one_div]
  change (∫⁻ s,g s ∂(∑ ij : Unit×Unit,(loadedSingleMeasure S c C ij.1 ij.2).mu))=_
  have U : (Finset.univ : Finset (Unit×Unit))={(((),()) : Unit×Unit)} := by
    ext q
    obtain ⟨u,v⟩ := q
    cases u; cases v
    simp
  rw [U,Finset.sum_singleton]
  change (∫⁻ s,g s ∂pairSpectrumMeasure p p (loadedPairWeight S c C () ()))=_
  rw [one_level_loaded_weight]
  have GG : Measurable (fun u=>g (pairPole p p u)) := Gm.comp (pair_pole_measurable _ _)
  rw [pairSpectrumMeasure,pairParameterMass,lintegral_map Gm (pair_pole_measurable _ _),
    lintegral_withDensity_eq_lintegral_mul _ (pair_density_measurable _ _ _) GG]
  apply lintegral_congr
  intro u
  change pairWeightDensity p p 1 u*g (pairPole p p u)=_
  rw [W,R]

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem actual_commuting_level_eq_measured_singleton (m : ι→ℝ) (M x a b δ : ℝ) (i : ι)
    (M0 : 0≤M) (X : 0≤x) (D : 0<δ) (I : δ≤m i) :
    let Y := D.trans_le I
    let S := commutingOneLevel (m i) Y
    let G : ∀ j : Unit,δ≤S.mass j^2 := fun _=>by simpa [S,commutingOneLevel,Real.sq_sqrt Y.le] using I
    commutingSingleMeasure m M x a b i =
      ENNReal.ofReal (commutingCM M) • (mixedExposureShearMeasure S x a b δ X D G).mu := by
  intro Y S G
  let Λ := exposureMeasure a b
  let k := exposurePairKernel S x a b δ
  let _ : IsFiniteMeasure Λ := by unfold Λ exposureMeasure; infer_instance
  let _ := exposurePairKernel_finite S x a b δ D
  let _ := parameter_probability
  ext C hC
  let g : ℝ→ℝ≥0∞ := C.indicator 1
  have GM : Measurable g := measurable_const.indicator hC
  have PM : Measurable (commutingShelledPole m x i) := by
    unfold commutingShelledPole commutingControlMass parameterFraction; fun_prop
  have W : Measurable (commutingSampleDensity m M x i) := by
    unfold commutingSampleDensity commutingControlMass; fun_prop
  have F : Measurable (fun q=>g (commutingShelledPole m x i q)) := GM.comp PM
  have WM : Measurable (fun q=>commutingSampleDensity m M x i q*g (commutingShelledPole m x i q)) := W.mul F
  change (commutingSingleMeasure m M x a b i) C=(ENNReal.ofReal (commutingCM M) • (k ∘ₘ Λ)) C
  rw [←lintegral_indicator_one hC,←lintegral_indicator_one hC]
  change (∫⁻ s,g s ∂commutingSingleMeasure m M x a b i)=∫⁻ s,g s ∂(ENNReal.ofReal (commutingCM M) • (k ∘ₘ Λ))
  rw [commutingSingleMeasure,lintegral_map GM PM,lintegral_withDensity_eq_lintegral_mul _ W F,commutingSamples]
  change (∫⁻ q : CommutingSample,commutingSampleDensity m M x i q*g (commutingShelledPole m x i q)
    ∂Λ.prod parameterMeasure)=_
  rw [lintegral_prod _ WM.aemeasurable,lintegral_smul_measure,smul_eq_mul,
    Measure.lintegral_bind (Kernel.aemeasurable _) GM.aemeasurable]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [exposure_support_inner a b] with q Q
  have h := exposurePairKernel_exact S x a b δ X D G q Q.1 Q.2
  change k q=_ at h
  rw [h,one_level_actual_conditional_read (m i) (x+q.1+q.2) δ Y (by linarith [Q.1.1,Q.2.1]) D G g GM,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  have R : commutingControlMass m x i q=m i+(x+q.1+q.2) := by unfold commutingControlMass; ring
  unfold commutingSampleDensity commutingShelledPole
  rw [R,←mul_assoc,←ENNReal.ofReal_mul (show 0≤commutingCM M by unfold commutingCM; positivity),div_eq_mul_inv]

#print axioms actual_commuting_level_eq_measured_singleton
end
end SAQG.Full.Dynamics
