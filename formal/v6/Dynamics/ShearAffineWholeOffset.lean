import Dynamics.ShearAffineTraceRectangle

/-! §15.5 ordinary two-sided common offset derivative. The measured
trace rectangle has a genuine open positive neighborhood: its bare
Hermitian H has a strict finite least eigenvalue and A,B are positive.
The two-sided derivative is obtained from the same four traces, then
identified with the independently evaluated original right derivative. -/
namespace SAQG.Full.Dynamics
open Matrix Unitary MeasureTheory Set Filter
open scoped Topology ComplexOrder Matrix.Norms.L2Operator Interval
noncomputable section
set_option maxHeartbeats 820000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem complex_positive_scalar_shift_nhds (A : @AffinePairMat ι) (D : A.PosDef) :
    ∀ᶠ z : ℝ in 𝓝 0, (A+z•1).PosDef := by
  let Y := D.isHermitian
  let l := Y.eigenvalues
  let u := Y.eigenvectorUnitary
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) u
  obtain ⟨k,_,K⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have P : 0<l k := D.eigenvalues_pos k
  have E : A=C (Matrix.diagonal fun i=>(l i:ℂ)) := Y.spectral_theorem
  filter_upwards [Ioi_mem_nhds (show -l k<(0:ℝ) from neg_lt_zero.2 P)] with z Z
  have EZ : A+z•1=C (Matrix.diagonal fun i=>(l i+z:ℝ)) := by
    have S : z•(1 : @AffinePairMat ι)=(z:ℂ)•(1 : @AffinePairMat ι) :=
      RCLike.real_smul_eq_coe_smul (K:=ℂ) z 1
    calc
      _ = C (Matrix.diagonal fun i=>(l i:ℂ))+(z:ℂ)•(C 1) := by rw [←E,map_one,S]
      _ = C ((Matrix.diagonal fun i=>(l i:ℂ))+(z:ℂ)•1) := by rw [map_add,map_smul]
      _ = _ := by
        congr 1
        ext i j
        by_cases e : i=j
        · subst j
          simp [Complex.ofReal_add]
        · simp [Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]
  rw [EZ]
  change ((u : @AffinePairMat ι)*Matrix.diagonal (fun i=>((l i+z:ℝ):ℂ))*star (u : @AffinePairMat ι)).PosDef
  apply (Matrix.IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U:=u))).2
  apply Matrix.posDef_diagonal_iff.2
  intro i
  have L : l k≤l i := K i (Finset.mem_univ _)
  have ZZ : -l k<z := Z
  exact Complex.pos_iff.2 ⟨by simpa using (show 0<l i+z by linarith [ZZ,L]),by simp⟩

omit [Fintype ι] [Nonempty ι] in
private theorem affine_loaded_scalar_shift (H₀ A B : @AffinePairMat ι) (x z : ℝ) (q : ℝ×ℝ) :
    affineLoadedMass H₀ A B (x+z) q=affineLoadedMass H₀ A B x q+z•1 := by
  unfold affineLoadedMass
  rw [add_smul]
  abel

/-- The original F′ is a true two-sided derivative of the measured
static guide. Its value and absolute strict comparison refer to the
same two-parameter affine mixed trace, not to a different normalization. -/
theorem affine_original_source_ordinary_offset_and_gamma
    (H₀ A B : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (PA : A.PosSemidef) (PB : B.PosSemidef)
    (A0 : 0≤a) (B0 : 0≤b) (C0 : 0<c)
    (W : ∀ q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, ∀ D : (affineLoadedMass H₀ A B x q).PosDef,
      ∀ i j,0≤affineSourceWeight _ A B D i j) :
    let μ := exposureMeasure a b
    let F := fun z=>affineMovingTransfer H₀ A B (x+z) a b c affineMovingPairParameter 0
    let d := -c*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B (fun _=>1) ∂μ)
    let γ := -c/2*(∫ q,affineSourceSlope (affineLoadedMass H₀ A B x q) A B parameterFraction ∂μ)
    HasDerivAt F d 0 ∧ d/12≤γ ∧
      (0 < μ {q | affineUnequalEvent (affineLoadedMass H₀ A B x q) A B} → d/12 < γ) := by
  intro μ F d γ
  let HH := affineLoadedMass H₀ A B x
  let G := fun (q : ℝ×ℝ) (z : ℝ)=>(shearTraceLog (HH q+z•1)).re
  let J := fun q : ℝ×ℝ=>(Matrix.trace ((1 : @AffinePairMat ι)*(shearIntegrableMatrixLog (HH q)+1))).re
  let f := fun z=>c*(G (a,b) z+G (0,0) z-G (a,0) z-G (0,b) z)
  let e := c*(J (a,b)+J (0,0)-J (a,0)-J (0,b))
  have P (q : ℝ×ℝ) (U : 0≤q.1) (V : 0≤q.2) : (HH q).PosDef :=
    affine_loaded_mass_posDef _ _ _ _ _ H PA PB U V
  have G' (q : ℝ×ℝ) (U : 0≤q.1) (V : 0≤q.2) : HasDerivAt (G q) (J q) 0 :=
    affine_positive_trace_hlogh_first (HH q) 1 (P q U V)
  have F' : HasDerivAt f e 0 :=
    ((((G' (a,b) A0 B0).add (G' (0,0) le_rfl le_rfl)).sub (G' (a,0) A0 le_rfl)).sub
      (G' (0,b) le_rfl B0)).const_mul c
  have FE : F=ᶠ[𝓝 0] f := by
    filter_upwards [complex_positive_scalar_shift_nhds (H₀+x•1) H] with z Z
    have Z' : (H₀+(x+z)•1).PosDef := by rw [add_smul,←add_assoc]; exact Z
    have E (q : ℝ×ℝ) (U : 0≤q.1) (V : 0≤q.2) :
        affineStaticTraceGuide H₀ A B (x+z) q=G q z := by
      let X := affineLoadedMass H₀ A B (x+z) q
      change (Matrix.trace (X*cfc Real.log X)).re=
        (Matrix.trace ((HH q+z•1)*shearIntegrableMatrixLog (HH q+z•1))).re
      have T := affine_loaded_mass_posDef H₀ A B (x+z) q Z' PA PB U V
      have LX := actual_positive_hermitian_matrix_log X T
      have Q : X=HH q+z•1 := affine_loaded_scalar_shift H₀ A B x z q
      rw [←LX,Q]
    unfold F f
    rw [affine_static_response_is_guide_rectangle H₀ A B (x+z) a b c A0 B0 Z' PA PB,
      E (a,b) A0 B0,E (0,0) le_rfl le_rfl,E (a,0) A0 le_rfl,E (0,b) le_rfl B0]
  have D0 : HasDerivAt F e 0 := F'.congr_of_eventuallyEq FE
  obtain ⟨R,U,V⟩ := affine_original_gamma_compares_to_measured_offset H₀ A B x a b c H PA PB C0 W
  have T : e=d := by
    have L := uniqueDiffWithinAt_Ioi (0:ℝ)
    exact (D0.hasDerivWithinAt.derivWithin L).symm.trans (R.derivWithin L)
  rw [T] at D0
  exact ⟨D0,U,V⟩

#print axioms affine_original_source_ordinary_offset_and_gamma
end
end SAQG.Full.Dynamics
