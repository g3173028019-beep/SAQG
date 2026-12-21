import Dynamics.RingSeamNullWindowImages
import Dynamics.RingRigidSeamExperiment

/-! The weighted physical image series is controlled uniformly near
the original one-mass support, for both physical twists and any
nonzero harmonic. -/
noncomputable section
open MeasureTheory Set Filter SAQG.Quantum
namespace SAQG.Full.Dynamics
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def originalPhysicalNullDensity (S : SpectralPort ι) (x a b θ l : ℝ) (h : ℤ) : ℝ :=
  (8*Real.pi)⁻¹ * ∑' w, originalPhysicalNullImage S x a b θ l h w

def ringNullWindowConstant (δ L : ℝ) (hδ : 0 < δ) : ℝ :=
  (8*Real.pi)⁻¹*(4/δ)*∑' w : ℤ, windingEnvelope
    (pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl) L w

theorem ringNullWindowConstant_nonneg (δ L : ℝ) (hδ : 0 < δ) :
    0 ≤ ringNullWindowConstant δ L hδ := by
  unfold ringNullWindowConstant
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => (Real.exp_pos _).le))

theorem original_null_density_window (S : SpectralPort ι)
    (x a b θ l δ s d η L : ℝ) (h : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hs : δ ≤ s) (hd : 0 ≤ d)
    (hη : 0 ≤ η) (hL : 0 < L) (hl : L/2 < l) (hg : ∀ i, δ ≤ S.mass i^2)
    (hθ : θ=0 ∨ θ=Real.pi) (hh : h ≠ 0)
    (hsmall : (axialGapMeasure S x a b).real {y | d < |y-s|} ≤ (a*b)*η) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    ‖originalPhysicalNullDensity S x a b θ l h - infiniteRingDensity P‖ ≤
      (a*b)*(d*(2/δ)+2*η)*ringNullWindowConstant δ L hδ := by
  intro P
  let Q := pointRingHeat (δ/2) (δ/2) (by positivity) le_rfl
  let C := (a*b)*(d*(2/δ)+2*η)*(4/δ)
  let A := originalPhysicalNullImage S x a b θ l h
  let B := fun w : ℤ => if w=0 then 0 else A w
  let D := fun w : ℤ => if w=0 then A 0 else 0
  have hD : Summable D := by
    simpa only [D] using (hasSum_ite_eq (0:ℤ) (A 0)).summable
  have hB (w : ℤ) : ‖B w‖ ≤ C*windingEnvelope Q L w := by
    by_cases hw : w=0
    · simp only [B,ite_eq_left hw,norm_zero]
      exact mul_nonneg (by unfold C; positivity) (Real.exp_pos _).le
    · simpa only [B,C,Q,ite_eq_right hw] using original_nonzero_image_window S x a b θ l δ s d η L h w
        ha hb hδ hs hd hη hL hl hg hθ hh hw hsmall
  have hW := (windingEnvelope_summable Q L hL).mul_left C
  have hBs := hW.of_norm_bounded hB
  have hA : A=B+D := by
    funext w
    by_cases hw : w=0
    · simp [B,D,hw]
    · simp [B,D,hw]
  have hDz : (∑' w, D w)=A 0 := by simp [D]
  have hz : A 0 = (8*Real.pi)*infiniteRingDensity P :=
    original_null_zero_image_line_density S x a b δ l θ h ha hb hδ hg
  have hEq : originalPhysicalNullDensity S x a b θ l h - infiniteRingDensity P =
      (8*Real.pi)⁻¹ * ∑' w, B w := by
    change (8*Real.pi)⁻¹*(∑' w, A w)-infiniteRingDensity P = _
    rw [hA]
    change (8*Real.pi)⁻¹*(∑' w, (B w+D w))-infiniteRingDensity P = _
    rw [hBs.tsum_add hD,hDz,hz]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hEq,norm_mul,Real.norm_of_nonneg (by positivity)]
  have hNs : Summable (fun w => ‖B w‖) := hW.of_norm_bounded (by simpa only [norm_norm] using hB)
  have hN := (norm_tsum_le_tsum_norm hNs).trans (hNs.tsum_le_tsum hB hW)
  rw [tsum_mul_left] at hN
  calc
    _ ≤ (8*Real.pi)⁻¹*(C*∑' w, windingEnvelope Q L w) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by unfold C ringNullWindowConstant Q; ring

def originalQuartetNullDensity (S : SpectralPort ι) (x a b l : ℝ) : ℝ :=
  (originalPhysicalNullDensity S x a b 0 l 1+
    3*originalPhysicalNullDensity S x a b Real.pi l 1)/4

theorem original_quartet_null_hasDerivAt (S : SpectralPort ι)
    (M x a b l δ : ℝ) (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    HasDerivAt (rigidQuartetNullExtension S M x a b l)
      (M/(4*Real.pi)*originalQuartetNullDensity S x a b l) 0 := by
  let C := M/(4*Real.pi)
  have H (θ : ℝ) : HasDerivAt (fun z => z*ringLoadedImageQuotient S M x a b θ l 1 z)
      (C*originalPhysicalNullDensity S x a b θ l 1) 0 := by
    have A := (ring_original_image_extension_null_value_and_slope S M x a b θ l δ 1 hδ hl hg).2
    change HasDerivAt (fun z => z*ringLoadedImageQuotient S M x a b θ l 1 z)
      ((M/(32*Real.pi^2))*(∑' w, originalPhysicalNullImage S x a b θ l 1 w)) 0 at A
    convert A using 1
    unfold C originalPhysicalNullDensity
    field_simp [Real.pi_ne_zero]
    ring
  have H' := ((H 0).add ((H Real.pi).const_mul 3)).div_const 4
  change HasDerivAt (rigidQuartetNullExtension S M x a b l)
    ((C*originalPhysicalNullDensity S x a b 0 l 1+
      3*(C*originalPhysicalNullDensity S x a b Real.pi l 1))/4) 0 at H'
  convert H' using 1
  unfold C originalQuartetNullDensity
  ring

theorem original_quartet_uniform_hasDerivWithinAt (S : SpectralPort ι)
    (M x a b l δ : ℝ) (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hl : 0 < l) (hg : ∀ i, δ ≤ S.mass i^2) :
    let P := loadedAxialHeat S x a b δ ha hb hδ hg
    HasDerivWithinAt (rigidQuartetUniformKernel S M x a b l)
      (M/(4*Real.pi)*seamMeanDensity P l) (Ici 0) 0 := by
  intro P
  let C := M/(4*Real.pi)
  have H₀ := loadedTemporalZ_hasDerivWithinAt S M x a b 0 l δ hx ha hb (.inl rfl) hl hδ hg
  have Hπ := loadedTemporalZ_hasDerivWithinAt S M x a b Real.pi l δ hx ha hb (.inr rfl) hl hδ hg
  have H := (H₀.add (Hπ.const_mul 3)).div_const 4
  change HasDerivWithinAt (rigidQuartetUniformKernel S M x a b l)
    ((C*ringImageEnergy P 0 l+3*(C*ringImageEnergy P Real.pi l))/4) (Ici 0) 0 at H
  convert H using 1
  unfold seamMeanDensity C
  ring

#print axioms original_null_density_window
#print axioms original_quartet_null_hasDerivAt
#print axioms original_quartet_uniform_hasDerivWithinAt
end SAQG.Full.Dynamics
