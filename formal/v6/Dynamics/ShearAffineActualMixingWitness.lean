import Dynamics.ShearAffineResponseCalibration
import Dynamics.ShearMixedChannels

/-! §15.5: a nonvacuous actual mixing mechanism. For equal positive
load matrices, noncommutation with the bare H survives every finite
load, forcing positive off-diagonal unequal-mass spectral weight on
the actual load rectangle and making the two physical laws distinct. -/
namespace SAQG.Full.Dynamics
open Unitary
open Matrix MeasureTheory Set Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator BigOperators Interval ENNReal
noncomputable section
set_option maxHeartbeats 760000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem affine_equal_load_weights_nonneg (H A : @AffinePairMat ι) (H0 : H.PosDef)
    (A0 : A.IsHermitian) (i j : ι) :
    affineSourceWeight H A A H0 i j=
      Complex.normSq ((conjStarAlgAut ℂ (@AffinePairMat ι) H0.isHermitian.eigenvectorUnitary).symm A i j) := by
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) H0.isHermitian.eigenvectorUnitary
  have HC : (C.symm A).IsHermitian := by
    change star (C.symm A)=C.symm A
    rw [←map_star,show star A=A from A0]
  have E : (C.symm A) j i=star ((C.symm A) i j) := (HC.apply j i).symm
  unfold affineSourceWeight
  change ((C.symm A) i j*(C.symm A) j i).re=_
  rw [E,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

theorem affine_equal_load_keeps_commutator (H₀ A : @AffinePairMat ι) (x : ℝ) (q : ℝ×ℝ) :
    affineLoadedMass H₀ A A x q*A-A*affineLoadedMass H₀ A A x q = H₀*A-A*H₀ := by
  unfold affineLoadedMass
  rw [add_mul,add_mul,add_mul,mul_add,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  abel

theorem affine_equal_load_visible_unequal (H A : @AffinePairMat ι) (D : H.PosDef)
    (AH : A.IsHermitian) (C0 : H*A-A*H≠0) :
    affineUnequalEvent H A A := by
  let Y := D.isHermitian
  let C := conjStarAlgAut ℂ (@AffinePairMat ι) Y.eigenvectorUnitary
  let U := C.symm A
  let lam := Y.eigenvalues
  have E : H=C (massDiagonal lam) := Y.spectral_theorem
  have J : C.symm H=massDiagonal lam := by rw [E,C.symm_apply_apply]
  have K : massDiagonal lam*U-U*massDiagonal lam≠0 := by
    intro Z
    apply C0
    apply C.symm.injective
    rw [map_sub,map_mul,map_mul]
    change C.symm H*U-U*C.symm H=C.symm 0
    rw [J,map_zero]
    exact Z
  have NZ : ∃ i j,(massDiagonal lam*U-U*massDiagonal lam) i j≠0 := by
    by_contra N
    push Not at N
    exact K (by ext i j; simpa using N i j)
  obtain ⟨i,j,N⟩ := NZ
  rw [mixed_mass_commutator_entry] at N
  have NE : lam i≠lam j := by
    intro E
    simp [E] at N
  have UU : U i j≠0 := by
    intro E
    simp [E] at N
  refine ⟨D,i,j,?_ ,NE⟩
  rw [affine_equal_load_weights_nonneg H A D AH i j]
  exact Complex.normSq_pos.2 UU

theorem affine_genuine_noncommuting_loads_distinguish_original_models
    (H₀ A : @AffinePairMat ι) (x a b c : ℝ)
    (H : (H₀+x•1).PosDef) (A0 : A.PosSemidef) (A1 : 0<a) (B1 : 0<b) (C1 : 0<c)
    (C0 : H₀*A-A*H₀≠0) :
    affineMovingTransfer H₀ A A x a b c affineMovingPairParameter ≠
      affineMovingTransfer H₀ A A x a b c affineInterpolatedParameter := by
  have W (q : ℝ×ℝ) (_ : q∈Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b)
      (D : (affineLoadedMass H₀ A A x q).PosDef) (i j : ι) :
      0≤affineSourceWeight _ A A D i j := by
    rw [affine_equal_load_weights_nonneg _ A D A0.isHermitian]
    exact Complex.normSq_nonneg _
  have S : Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b ⊆ {q | affineUnequalEvent (affineLoadedMass H₀ A A x q) A A} := by
    intro q Q
    have HD := affine_loaded_mass_posDef H₀ A A x q H A0 A0 Q.1.1.le Q.2.1.le
    exact affine_equal_load_visible_unequal _ _ HD A0.isHermitian
      (by rw [affine_equal_load_keeps_commutator]; exact C0)
  have P : 0<exposureMeasure a b (Ioc (0:ℝ) a ×ˢ Ioc (0:ℝ) b) := by
    unfold exposureMeasure
    rw [Measure.prod_prod]
    simp only [Measure.restrict_apply measurableSet_Ioc,inter_self,Real.volume_Ioc,sub_zero]
    rw [←ENNReal.ofReal_mul A1.le]
    exact ENNReal.ofReal_pos.2 (mul_pos A1 B1)
  exact ((affine_original_moving_models_distinguished H₀ A A x a b c H A0 A0 C1 W).2.2.2.2
    (P.trans_le (measure_mono S))).2

/-- Explicit positive two-level noncommuting witness, in addition to
the general theorem. The original pair and interpolation response
functions are genuinely distinct on this physically admissible load family. -/
theorem affine_complex_mixing_concrete_positive_witness :
    let l := fun i : Fin 2=>(i.val:ℝ)+1
    let H₀ := massDiagonal l
    let A : Matrix (Fin 2) (Fin 2) ℂ := fun _ _=>1
    affineMovingTransfer H₀ A A 0 1 1 (1/(32*Real.pi^2)) affineMovingPairParameter ≠
      affineMovingTransfer H₀ A A 0 1 1 (1/(32*Real.pi^2)) affineInterpolatedParameter := by
  intro l H₀ A
  have H0 : H₀.PosDef := by
    unfold H₀ massDiagonal
    apply Matrix.posDef_diagonal_iff.2
    intro i
    exact Complex.pos_iff.2 ⟨by unfold l; simp; positivity,by simp⟩
  have PA : A.PosSemidef := by
    let F : Matrix Unit (Fin 2) ℂ := fun _ _=>1
    have E : Fᴴ*F=A := by
      ext i j
      change (∑ k : Unit, (Fᴴ) i k*F k j) = 1
      simp only [Finset.univ_unique,Finset.sum_singleton]
      change star (1 : ℂ)*1=1
      simp
    rw [←E]
    exact Matrix.posSemidef_conjTranspose_mul_self F
  have C : H₀*A-A*H₀≠0 := by
    intro N
    have E := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ=>T 0 1) N
    change (massDiagonal l*A-A*massDiagonal l) 0 1=0 at E
    rw [mixed_mass_commutator_entry] at E
    norm_num [l,A] at E
  apply affine_genuine_noncommuting_loads_distinguish_original_models _ _ _ _ _ _
    (by simpa only [zero_smul,add_zero] using H0) PA zero_lt_one zero_lt_one (by positivity) C

#print axioms affine_equal_load_visible_unequal
#print axioms affine_genuine_noncommuting_loads_distinguish_original_models
#print axioms affine_complex_mixing_concrete_positive_witness
end
end SAQG.Full.Dynamics
