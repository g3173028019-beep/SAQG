import Dynamics.ShearAffinePairExposure
import Dynamics.PairDensity

/-! Original §15.5 equations dsp:pair and dsp:unequal apply to the
same arbitrary complex Hermitian loaded spectrum, one actual load at a
time. The fixed-load theorem does not choose a measurable eigenframe
across the load rectangle. -/
namespace SAQG.Full.Dynamics

open Set MeasureTheory Matrix
open scoped BigOperators ComplexOrder

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def affinePairMass (H : @AffinePairMat ι) (D : H.PosDef) (i : ι) : ℝ :=
  Real.sqrt (D.isHermitian.eigenvalues i)

theorem affine_pair_mass_pos (H : @AffinePairMat ι) (D : H.PosDef) (i : ι) :
    0 < affinePairMass H D i := Real.sqrt_pos.2 (D.eigenvalues_pos i)

theorem affine_pair_mass_square (H : @AffinePairMat ι) (D : H.PosDef) (i : ι) :
    (affinePairMass H D i)^2 = D.isHermitian.eigenvalues i :=
  Real.sq_sqrt (D.eigenvalues_pos i).le

/-- Each original ordered pair at any actual positive affine load has
its own positive finite Stieltjes measure. Its *same* measure is the
genuine two-branch pushforward (zero at and below the threshold), and
the optical conversion is exactly the written 4π c_M w factor. -/
theorem actual_affine_ordered_pair_spectral_density (H A B : @AffinePairMat ι)
    (D : H.PosDef) (cM : ℝ) (C : 0 ≤ cM)
    (W : ∀ i j, 0 ≤ affineSourceWeight H A B D i j) (i j : ι) :
    let m := affinePairMass H D i
    let n := affinePairMass H D j
    let w := cM * affineSourceWeight H A B D i j
    ∃ P : PositiveShearMeasure,
      P.minGap = (m+n)^2 ∧
      IsLeast (pairPole m n '' Ioo (0:ℝ) 1) ((m+n)^2) ∧
      P.mu = (volume.restrict (Ioi ((m+n)^2))).withDensity
        (fun s => 2*oneBranchPairDensity m n w s) ∧
      (∀ z : ℝ, 0 ≤ z → P.response z = w * (∫ u in (0:ℝ)..1,
        (mix u (D.isHermitian.eigenvalues i) (D.isHermitian.eigenvalues j) +
          parameterFraction u*z)⁻¹)) ∧
      ∀ s : ℝ, (m+n)^2 < s →
        2*Real.pi*s^2*(2*oneBranchPairDensity m n w s).toReal =
          4*Real.pi*w*s/Real.sqrt (pairDiscriminant m n s) := by
  intro m n w
  have hm : 0 < m := affine_pair_mass_pos H D i
  have hn : 0 < n := affine_pair_mass_pos H D j
  have hw : 0 ≤ w := mul_nonneg C (W i j)
  refine ⟨positivePairMeasure m n w hm hn hw, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · obtain ⟨U, E⟩ := pairPole_threshold_attained m n hm hn
      exact ⟨m/(m+n),U,E⟩
    · rintro s ⟨u,U,rfl⟩
      exact pairPole_threshold m n u U
  · exact pair_spectrum_density m n w hm hn
  · intro z Z
    have E := positive_pair_response m n w z hm hn hw Z
    rw [E]
    have mi : m^2 = D.isHermitian.eigenvalues i := affine_pair_mass_square H D i
    have nj : n^2 = D.isHermitian.eigenvalues j := affine_pair_mass_square H D j
    simp only [pairParameter,mi,nj]
  · exact fun s S => clamped_pair_density m n w s hm hn hw S

/-- The fixed-coordinate trace used in the physical moving law really
sums those same ordered channels, with the same ξ in the Feynman
momentum prefactor and its interpolated squared mass. -/
theorem actual_affine_pair_work_uses_ordered_masses (H A B : @AffinePairMat ι)
    (D : H.PosDef) (u z : ℝ) (U : u ∈ Icc (0:ℝ) 1) (Z : 0 ≤ z) :
    affinePairWork H A B u (parameterFraction u*z) 1 =
      ∑ i,∑ j,affineSourceWeight H A B D i j *
        (pairParameter (affinePairMass H D i) (affinePairMass H D j) u +
          parameterFraction u*z)⁻¹ := by
  have X : 0 ≤ parameterFraction u*z := mul_nonneg
    (mul_nonneg U.1 (sub_nonneg.mpr U.2)) Z
  rw [affine_pair_work_actual_frame H A B D u (parameterFraction u*z) U X 1]
  simp only [pow_one,pairParameter,affine_pair_mass_square,affineSourceWeight]

#print axioms actual_affine_ordered_pair_spectral_density
#print axioms actual_affine_pair_work_uses_ordered_masses

end
end SAQG.Full.Dynamics
