import S09Scaled
namespace SAQG.Sections.Gravity.MaterialGramConnection.S09
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open Filter
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

open SAQG.Quantum.MaterialRankClosure (Reference)
open SAQG.Sections.Gravity.MaterialGramProjection
open Matrix
namespace Launch
variable {p : ChartParameters} (b : Launch p)

def mixed (E : Fin 3 → Tangent) (e : ℝ) : Mat3 :=
  Matrix.of fun i k => targetPair p.κ (b.corrected (E i) e) (b.M k e)

def mixedJet (E : Fin 3 → Tangent) : Mat3 :=
  Matrix.of fun i k => targetPair p.κ (E i) (b.M' k)

def rhs (r : Reference) (n : ℕ) (ζ y : ℝ) (E : Fin 3 → Tangent) (e : ℝ) : Col3 :=
  fun i => -(targetPair p.κ (b.corrected (E i) e) (b.drive r n ζ y e))/2

theorem mixed_jet (E : Fin 3 → Tangent) (hE : ∀ i, targetPair p.κ (E i) (N p b.q) = 0)
    (i k : Fin 3) :
    b.mixed E 0 i k = 0 ∧ HasDerivAt (fun e => b.mixed E e i k) (b.mixedJet E i k) 0 := by
  have z : b.corrected (E i) 0 = E i := by simp [corrected,actualCorrectedMovingNormal]
  have ht : targetPair p.κ (b.V 0) (N p b.q)=0 := by
    rw [V,b.v0,(arc_velocity p b.q b.phase T).1,time_no_width]
  have H : HasDerivAt (b.corrected (E i)) (targetPair p.κ (E i) (vel p b.q b.d) • b.V 0) 0 :=
    corrected_deriv p.κ (b.V 0) (vel p b.q b.d) (E i)
  constructor
  · change targetPair p.κ (b.corrected (E i) 0) (b.M k 0)=0
    rw [z,b.mZero,pairR,hE,mul_zero]
  · have D := pair_deriv p.κ H (b.mDeriv k)
    rw [b.mZero,z,pairL,pairR,ht,mul_zero,mul_zero,zero_add] at D
    exact D

theorem rhs_jet (r : Reference) (n : ℕ) (ζ y : ℝ)
    (hr : b.q = temporalQuietRing 0 y)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0)
    (E : Fin 3 → Tangent) (hE : ∀ i, targetPair p.κ (E i) (N p b.q) = 0)
    (h₀ : ∀ i, targetPair p.κ (E i) (b.seed r y 0) = if i=0 then 1 else 0)
    (h₁ : ∀ i, targetPair p.κ (E i) (b.seed r y 1) = if i=1 then 1 else 0)
    (i : Fin 3) :
    b.rhs r n ζ y E 0 i = 0 ∧ HasDerivAt (fun e => b.rhs r n ζ y E e i)
      (sourceLeadingTimeForcing n ζ y i) 0 := by
  have H := b.projected r n ζ y hr hD hj hM hd (E i) (hE i)
  have D := H.2
  rw [h₀,h₁] at D
  refine ⟨H.1,?_⟩
  have F : -ζ * Real.sin (n*y) * (if i=0 then 1 else 0) +
      ζ*n * Real.cos (n*y) * (if i=1 then 1 else 0) = sourceLeadingTimeForcing n ζ y i := by
    fin_cases i <;> simp [sourceLeadingTimeForcing]
  rw [F] at D
  exact D

theorem actual_time_limit (r : Reference) (n : ℕ) (ζ y : ℝ)
    (hr : b.q = temporalQuietRing 0 y)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0)
    (E : Fin 3 → Tangent) (hE : ∀ i, targetPair p.κ (E i) (N p b.q) = 0)
    (h₀ : ∀ i, targetPair p.κ (E i) (b.seed r y 0) = if i=0 then 1 else 0)
    (h₁ : ∀ i, targetPair p.κ (E i) (b.seed r y 1) = if i=1 then 1 else 0)
    (hL : (b.mixedJet E).det ≠ 0)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : ℝ→H→Laboratory) (U Ui : ℝ→H→M3) (q : H) (d : Fin 4→H) (A : ℝ→Fin 9→Tangent)
    (cut : ∀ᶠ e in 𝓝[≠] (0:ℝ),
      AnalyticFieldAt (F e) (U e) (Ui e) q ∧
      (actualMaterialNineNormalMatrix p.κ (F e) (U e) (Ui e) q d (A e)).det ≠ 0 ∧
      (∀ i j k : Fin 3, targetPair p.κ (A e (Fin.natAdd 6 i))
        (secondForm (F e) (U e) (Ui e) (d j.succ) (d k.succ) q)=0) ∧
      (∀ i, A e (Fin.natAdd 6 i) = b.corrected (E i) e) ∧
      secondForm (F e) (U e) (Ui e) (d 0) (d 0) q = b.drive r n ζ y e ∧
      (∀ k : Fin 3, secondForm (F e) (U e) (Ui e) (d 0) (d k.succ) q = b.M k e)) :
    Tendsto (fun e => actualSourceMixedTimeCoefficients
      (actualMaterialMissingArray p.κ (F e) (U e) (Ui e) q d (A e))) (𝓝[≠] (0:ℝ))
      (𝓝 ((b.mixedJet E)⁻¹ *ᵥ sourceLeadingTimeForcing n ζ y)) := by
  apply scaled_limit (b.mixed E) (b.rhs r n ζ y E) _ _ _ hL (b.mixed_jet E hE)
    (b.rhs_jet r n ζ y hr hD hj hM hd E hE h₀ h₁)
  filter_upwards [cut] with e c
  obtain ⟨hf,Hd,hs,hn,htt,hm⟩ := c
  have R := original_computed_C_exact_physical_projected_time_rows p.κ hf d (A e) Hd hs
  have Rm : actualSourceProjectedMixedRows p.κ (F e) (U e) (Ui e) q d (A e) = b.mixed E e := by
    ext i k
    change targetPair p.κ (A e (Fin.natAdd 6 i))
      (secondForm (F e) (U e) (Ui e) (d 0) (d k.succ) q) = _
    rw [hn,hm]
    rfl
  have Rb : actualSourceProjectedTimeRhs p.κ (F e) (U e) (Ui e) q d (A e) = b.rhs r n ζ y E e := by
    funext i
    unfold actualSourceProjectedTimeRhs
    rw [hn,htt]
    rfl
  rw [Rm,Rb] at R
  exact R

theorem physical_limit (r : Reference) (n : ℕ) (ζ y : ℝ)
    (hr : b.q = temporalQuietRing 0 y)
    (hD : (offsetDecodedMatrix p b.q).det ≠ 0) (hj : AnalyticCKJetAt b.jet 0)
    (hM : AnalyticAt ℝ (movingActualMark p) (b.q,b.s 2))
    (hd : (analyticCKMatrix p (b.jet 0) (quietPhysicalSeed r 2 y)).det ≠ 0)
    (E : Fin 3 → Tangent) (hE : ∀ i, targetPair p.κ (E i) (N p b.q) = 0)
    (h₀ : ∀ i, targetPair p.κ (E i) (b.seed r y 0) = if i=0 then 1 else 0)
    (h₁ : ∀ i, targetPair p.κ (E i) (b.seed r y 1) = if i=1 then 1 else 0)
    (α β c₁ c₂ η : ℝ) (X Z : Mat3) (hα : α≠0) (hβ : β≠0)
    (hL : (actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y)
      X Z α⁻¹ β⁻¹).det ≠ 0)
    (hRate : b.mixedJet E =
      actualHarmonicGradientTemplate (sourceLeadingMixedHarmonic n c₁ c₂ η y)
        X Z α⁻¹ β⁻¹ * actualSourceGradientMatrix α β)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : ℝ→H→Laboratory) (U Ui : ℝ→H→M3) (q : H) (d : Fin 4→H) (A : ℝ→Fin 9→Tangent)
    (cut : ∀ᶠ e in 𝓝[≠] (0:ℝ),
      AnalyticFieldAt (F e) (U e) (Ui e) q ∧
      (actualMaterialNineNormalMatrix p.κ (F e) (U e) (Ui e) q d (A e)).det ≠ 0 ∧
      (∀ i j k : Fin 3, targetPair p.κ (A e (Fin.natAdd 6 i))
        (secondForm (F e) (U e) (Ui e) (d j.succ) (d k.succ) q)=0) ∧
      (∀ i, A e (Fin.natAdd 6 i) = b.corrected (E i) e) ∧
      secondForm (F e) (U e) (Ui e) (d 0) (d 0) q = b.drive r n ζ y e ∧
      (∀ k : Fin 3, secondForm (F e) (U e) (Ui e) (d 0) (d k.succ) q = b.M k e)) :
    Tendsto (fun e => actualSourceMixedTimeCoefficients
      (actualMaterialMissingArray p.κ (F e) (U e) (Ui e) q d (A e))) (𝓝[≠] (0:ℝ))
      (𝓝 (finiteGradientTimeSolve (sourceLeadingMixedHarmonic n c₁ c₂ η y)
        X Z (sourceLeadingTimeForcing n ζ y) (α⁻¹,β⁻¹))) := by
  let L := sourceLeadingMixedHarmonic n c₁ c₂ η y
  let J := actualHarmonicGradientTemplate L X Z α⁻¹ β⁻¹
  let a := sourceLeadingTimeForcing n ζ y
  let D := actualSourceGradientMatrix α β
  let I := actualSourceGradientMatrix α⁻¹ β⁻¹
  have hend : I * D = 1 := time_gradient_inverse_exact α β hα hβ
  have dD : D.det ≠ 0 := by
    have e := congrArg Matrix.det hend
    rw [Matrix.det_mul,Matrix.det_one] at e
    exact (mul_ne_zero_iff.mp (show I.det*D.det≠0 by rw [e]; exact one_ne_zero)).2
  have dM : (b.mixedJet E).det ≠ 0 := by
    rw [hRate,Matrix.det_mul]
    exact mul_ne_zero hL dD
  have DD : (b.mixedJet E)⁻¹ = I * J⁻¹ := by
    have A : (I * J⁻¹) * b.mixedJet E = 1 := by
      rw [hRate]
      change I * J⁻¹ * (J * D) = 1
      rw [← Matrix.mul_assoc,Matrix.mul_assoc I J⁻¹ J,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL), Matrix.mul_one, hend]
    calc
      (b.mixedJet E)⁻¹ = 1 * (b.mixedJet E)⁻¹ := (Matrix.one_mul _).symm
      _ = I * J⁻¹ := by
        rw [← A,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dM), Matrix.mul_one]
  have K (u : Col3) : I *ᵥ u = fromInverseGradientCoefficients (α⁻¹,β⁻¹) u := by
    funext i
    fin_cases i <;> simp [I,actualSourceGradientMatrix,Matrix.mulVec_diagonal,
      fromInverseGradientCoefficients]
  have Q := b.actual_time_limit r n ζ y hr hD hj hM hd E hE h₀ h₁ dM F U Ui q d A cut
  rw [DD,← Matrix.mulVec_mulVec,K] at Q
  exact Q

#print axioms physical_limit
#print axioms actual_time_limit
#print axioms mixed_jet
#print axioms rhs_jet
end Launch
end
end SAQG.Sections.Gravity.MaterialGramConnection.S09
