import First9
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false
open SAQG.Quantum.MaterialTwelveRows (SourceRange)
open SAQG.Sections.Gravity.QuietAnalyticChart SAQG.Sections.Gravity.MaterialMarkRemainder
open SAQG.Sections.Gravity.MaterialSecondJets
open SAQG.Sections.Gravity.QuietMaterialReference hiding Tangent
open SAQG.Sections.Gravity.MaterialGramConnection.Quiet9

open S09 (Launch)
attribute [local irreducible] movingLaboratory movingU movingInv
variable {p : ChartParameters}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Squared norm in the prescribed quiet metric, order (t,x,z,y). -/
def intervalSq (s : ℝ) (C : Mat4) : ℝ :=
  -1 + (C 0 1)^2 + (C 0 2)^2 + s^2 * (C 0 3)^2

theorem interval_continuous (s : ℝ) : Continuous (intervalSq s) := by
  have h (i : Fin 4) : Continuous (fun x : Mat4 => x 0 i) :=
    continuous_id.matrix_elem 0 i
  exact ((continuous_const.add ((h 1).pow 2)).add ((h 2).pow 2)).add
    (continuous_const.mul ((h 3).pow 2))

theorem transport_limit {n : ℕ} {y ζ c₁ c₂ : ℝ} {C : Gradient × ℝ → Mat4}
    (lim : Tendsto C sequenceFilter (𝓝 (limitMatrix p n y ζ c₁ c₂)))
    (small : |p.S0*ζ| < sourceLeadingHarmonicMinor n c₁ c₂ y) :
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), intervalSq p.S0 (C (g,e)) < 0 := by
  let D := sourceLeadingHarmonicMinor n c₁ c₂ y
  have d : 0 < D := (abs_nonneg _).trans_lt small
  have h : |p.S0*(ζ / D)| < 1 := by
    rw [←mul_div_assoc,abs_div,abs_of_pos d,div_lt_one d]
    exact small
  have sign : intervalSq p.S0 (limitMatrix p n y ζ c₁ c₂) < 0 := by
    change -1+(0:ℝ)^2+0^2+p.S0^2*(ζ/D)^2 < 0
    rw [←mul_pow]
    obtain ⟨lo,hi⟩ := abs_lt.mp h
    nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  have u := ((interval_continuous p.S0).tendsto _).comp lim
  have v : ∀ᶠ w in sequenceFilter, intervalSq p.S0 (C w) < 0 :=
    u.eventually_lt_const sign
  exact v

/-- The subsequent spatial tilt is taken only after fixing the
gradients and a nonzero temporal amplitude. The strict inequalities
are open. The tilt does not repair degeneracy at the quiet point. -/
theorem tilt_after_amplitude {s : ℝ} {A : Gradient × ℝ → Mat4}
    (B : (Gradient × ℝ) → ℝ → Mat4)
    (h : ∀ᶠ w in sequenceFilter, (B w 0 = A w) ∧ ContinuousAt (B w) 0)
    (d : ∀ᶠ w in sequenceFilter, 0 < (A w).det)
    (t : ∀ᶠ w in sequenceFilter, intervalSq s (A w) < 0) :
    ∀ᶠ g in (atTop : Filter Gradient), ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ᶠ δ in 𝓝[≠] (0:ℝ),
      0 < (B (g,e) δ).det ∧ intervalSq s (B (g,e) δ) < 0 ∧ -(e*δ) ≠ 0 := by
  have detC : Continuous (fun C : Mat4 => C.det) := continuous_id.matrix_det
  have nz : ∀ᶠ w in sequenceFilter, w.2 ≠ 0 := by
    exact eventually_curry_iff.mpr (Eventually.of_forall fun _ => self_mem_nhdsWithin)
  have E : ∀ᶠ w in sequenceFilter, ∀ᶠ δ in 𝓝[≠] (0:ℝ),
      0 < (B w δ).det ∧ intervalSq s (B w δ) < 0 ∧ -(w.2*δ) ≠ 0 := by
    filter_upwards [h,d,t,nz] with w hw hd ht ne
    have f : Tendsto (B w) (𝓝[≠] (0:ℝ)) (𝓝 (A w)) := by
      rw [←hw.1]
      exact hw.2.tendsto.mono_left nhdsWithin_le_nhds
    have a := ((detC.tendsto _).comp f).eventually_const_lt hd
    have b := (((interval_continuous s).tendsto _).comp f).eventually_lt_const ht
    filter_upwards [a,b,self_mem_nhdsWithin] with δ i j k
    exact ⟨i,j,neg_ne_zero.mpr (mul_ne_zero ne k)⟩
  exact E

#print axioms transport_limit
#print axioms tilt_after_amplitude
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
