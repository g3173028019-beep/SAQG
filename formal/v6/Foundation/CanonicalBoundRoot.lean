import Foundation.CanonicalContact

/-! The unique physical bound depth below the prepared planar
Hamiltonian's reference level (E₀+J). The eigenvector occurs in the
canonical perturbed full-plane operator graph. -/
set_option autoImplicit false
namespace SAQG.Foundation.CanonicalBoundRoot
open MeasureTheory Filter Set
open AreaHilbert LogPolar PlanarFourier PlanarResolvent
open PlanarSelfAdjoint CanonicalContact GeneratorSquare ContactAnalysis

noncomputable def boundEnergy (E₀ J d : ℝ) : ℝ := E₀+J-d

noncomputable def preparedP {w : ℝ} (hw : 0 < w) (a₁ a₂ : ℝ) : PlanarL2 →L[ℂ] PlanarL2 :=
  InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂) (planarPrepared hw a₁ a₂)

theorem shifted_square_exact {lam d : ℝ} (hl : lam ≠ 0) (f g : PlanarL2) :
    (f,g) ∈ ShiftedPlanarDomain lam d ↔
      ∃ h k : PlanarL2, (f,h) ∈ planarDilationGraph ∧
        (h,k) ∈ planarDilationGraph ∧ g = (lam : ℂ) • k + (d : ℂ) • f := by
  unfold ShiftedPlanarDomain squareWeight
  rw [real_planarGraph_scale_shift _ hl]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨h,h₁,h₂⟩ := (planar_dilation_square_graph f k).mp hk
    exact ⟨h,k,h₁,h₂,rfl⟩
  · rintro ⟨h,k,h₁,h₂,rfl⟩
    exact ⟨k,(planar_dilation_square_graph f k).mpr ⟨h,h₁,h₂⟩,rfl⟩

theorem bound_graph_matches_shifted {w lam d : ℝ} (hw : 0 < w) (hl : lam ≠ 0)
    (a₁ a₂ E₀ J : ℝ) (f : PlanarL2) :
    (f,(boundEnergy E₀ J d : ℂ) • f) ∈ canonicalHamiltonianGraph hw a₁ a₂ lam E₀ J ↔
      (f,(J : ℂ) • preparedP hw a₁ a₂ f) ∈ ShiftedPlanarDomain lam d := by
  rw [canonicalHamiltonian_graph_exact hw hl,shifted_square_exact hl]
  unfold boundEnergy preparedP
  push_cast
  rw [sub_smul]
  constructor
  · rintro ⟨h,k,hh,hk,he⟩
    refine ⟨h,k,hh,hk,?_⟩
    have ht := congrArg (fun u : PlanarL2 =>
      u + (J : ℂ) • InnerProductSpace.rankOne ℂ (planarPrepared hw a₁ a₂) (planarPrepared hw a₁ a₂) f
      - ((E₀ : ℂ)+(J : ℂ)) • f + (d : ℂ) • f) he
    convert ht using 1 <;> abel
  · rintro ⟨h,k,hh,hk,he⟩
    refine ⟨h,k,hh,hk,?_⟩
    rw [he]
    abel

theorem physical_bound_iff_kernel {w lam d : ℝ} (hw : 0 < w) (hl : 0 < lam) (hd : 0 < d)
    (a₁ a₂ E₀ J : ℝ) :
    (∃ f : PlanarL2, f ≠ 0 ∧
      (f,(boundEnergy E₀ J d : ℂ) • f) ∈ canonicalHamiltonianGraph hw a₁ a₂ lam E₀ J) ↔
      1 = J * physicalGapKernel lam d (a₁^2+a₂^2) w := by
  rw [← exact_planar_contact_eigen_iff hl hd hw a₁ a₂ J]
  constructor
  · rintro ⟨f,hf,h⟩
    have h' := (bound_graph_matches_shifted hw hl.ne' a₁ a₂ E₀ J f).mp h
    refine ⟨⟨(f,(J : ℂ) • preparedP hw a₁ a₂ f),h'⟩,?_ ,rfl⟩
    intro he
    have hf' := congrArg (fun q : ShiftedPlanarDomain lam d => q.val.1) he
    exact hf hf'
  · rintro ⟨ψ,hψ,he⟩
    let f : PlanarL2 := ψ.val.1
    refine ⟨f,?_ ,?_⟩
    · intro hf
      have h2 : ψ.val.2 = 0 := planarGraph_real_single _ ψ.val ψ.property hf
      exact hψ (Subtype.ext (Prod.ext hf h2))
    · apply (bound_graph_matches_shifted hw hl.ne' a₁ a₂ E₀ J f).mpr
      change ψ.val.2 = (J : ℂ) • preparedP hw a₁ a₂ f at he
      rw [← he]
      exact ψ.property

theorem unique_prepared_bound_depth {w lam J : ℝ} (hw : 0 < w) (hl : 0 < lam) (hJ : 0 < J)
    (a₁ a₂ E₀ : ℝ) :
    ∃! d : ℝ, 0 < d ∧ ∃ f : PlanarL2, f ≠ 0 ∧
      (f,(boundEnergy E₀ J d : ℂ) • f) ∈ canonicalHamiltonianGraph hw a₁ a₂ lam E₀ J := by
  obtain ⟨δ,hδ,hU⟩ := unique_positive_spectralRoot (w := w) (s := a₁^2+a₂^2) hl hJ (by positivity)
  refine ⟨δ,⟨hδ.1,(physical_bound_iff_kernel hw hl hδ.1 a₁ a₂ E₀ J).2 hδ.2⟩,?_⟩
  intro d hd
  exact hU d ⟨hd.1,(physical_bound_iff_kernel hw hl hd.1 a₁ a₂ E₀ J).1 hd.2⟩

end SAQG.Foundation.CanonicalBoundRoot
