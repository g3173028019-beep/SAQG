import Dynamics.DressedCovariantFockOperator
import Dynamics.DressedIsospectralCompletion
import Dynamics.DressedCovariantScalarGamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Literal positive half-line integral for the held generator of
§18.11, expressed in the true B frame. The two exponential factors
must act on opposite indices of the unsigned YYᵀ. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix Set MeasureTheory SAQG.Quantum DressedMountFock
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)

theorem actual_covariant_held_generator_integral_in_positive_frame
    (S : SpectralPort ι) (x a b : ℝ) (Y : Matrix M Copy ℝ) (i j : M) :
    let U := actualCovariantBodyFrame S x a b
    let μ := actualCovariantBodyMass S x a b
    (Uᵀ*actualCovariantMountGenerator S x a b Y*U) i j =
      ∫ s in Ioi (0:ℝ), Real.exp (-s*μ i)*(Uᵀ*(Y*Yᵀ)*U) i j*Real.exp (-s*μ j) := by
  intro U μ
  have hμ : 0 < μ i+μ j := add_pos (actual_covariant_body_mass_positive S x a b i)
    (actual_covariant_body_mass_positive S x a b j)
  let z := (Uᵀ*(Y*Yᵀ)*U) i j
  have hfun : (fun s : ℝ => Real.exp (-s*μ i)*z*Real.exp (-s*μ j)) =
    fun s => z*Real.exp (-(μ i+μ j)*s) := by
    funext s
    rw [show Real.exp (-s*μ i)*z*Real.exp (-s*μ j)=
      z*(Real.exp (-s*μ i)*Real.exp (-s*μ j)) by ring,← Real.exp_add]
    congr 2
    ring
  change _ = ∫ s in Ioi (0:ℝ), Real.exp (-s*μ i)*z*Real.exp (-s*μ j)
  rw [hfun,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hμ)]
  have hA : (Uᵀ*actualCovariantMountGenerator S x a b Y*U) i j = z/(μ i+μ j) :=
    actual_covariant_held_generator_entry S x a b Y i j
  rw [hA]
  simp only [mul_zero,Real.exp_zero]
  field_simp [hμ.ne'] <;> ring

theorem actual_covariant_held_generator_positive_semidefinite
    (S : SpectralPort ι) (x a b : ℝ) (Y : Matrix M Copy ℝ) :
    (actualCovariantMountGenerator S x a b Y).PosSemidef := by
  apply actual_sylvester_solution_positive_semidefinite _
    (actualDressedOctetMagnitude S x a b) (Y*Yᵀ)
  · exact actual_covariant_mount_generator_symmetric S x a b Y
  · exact actual_covariant_body_positive S x a b
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Y
  · exact actual_covariant_mount_generator_sylvester S x a b Y

private theorem covariant_held_complex_hermitian (T : Matrix M M ℝ) (h : Tᵀ=T) :
    star (T.map Complex.ofRealHom)=T.map Complex.ofRealHom := by
  ext i j
  change star (Complex.ofReal (T j i))=Complex.ofReal (T i j)
  simpa only [Complex.star_def,Complex.conj_ofReal,Matrix.transpose_apply] using
    congrArg Complex.ofReal (congrArg (fun Z : Matrix M M ℝ => Z i j) h)

theorem actual_covariant_held_scalar_mass_square_rotation
    (S : SpectralPort ι) (x a b ε : ℝ) (Y : Matrix M Copy ℝ) :
    let A := (actualCovariantMountGenerator S x a b Y).map Complex.ofRealHom
    let B := (actualDressedOctetMagnitude S x a b).map Complex.ofRealHom
    let U := NormedSpace.exp (ε • (Complex.I • A))
    star (signedVertexMass (Complex.I • A) B ε)*signedVertexMass (Complex.I • A) B ε =
      star U*(B*B)*U := by
  intro A B U
  have hA : star A=A := covariant_held_complex_hermitian _
    (actual_covariant_mount_generator_symmetric S x a b Y)
  have hB₀ : (actualDressedOctetMagnitude S x a b)ᵀ=actualDressedOctetMagnitude S x a b := by
    rw [transpose_star_real]
    exact (actual_covariant_body_positive S x a b).isHermitian.eq
  have hB : star B=B := covariant_held_complex_hermitian _ hB₀
  have hI : star (Complex.I • A)=-(Complex.I • A) := by
    simp only [star_smul,Complex.star_def,Complex.conj_I,hA,neg_smul]
  exact signed_vertex_squared_mass_unitary_conjugation (Complex.I • A) B hI hB ε

#print axioms actual_covariant_held_scalar_mass_square_rotation

theorem actual_covariant_held_dirac_generator_vacuum_charge_zero
    {κ : Type*} [Fintype κ] (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) (k : κ→ℝ) (p : κ≃κ) (hp : ∀ t,k (p t)= -k t) :
    let U := actualCovariantBodyFrame S x a b
    let A := Uᵀ*actualCovariantMountGenerator S x a b Y*U
    (∑ t : κ, ∑ i : M, ((A i i:ℝ):ℂ)*actualCovariantDiracVacuumDiagonal S x a b (k t) i)=0 := by
  intro U A
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.mul_sum,actual_covariant_dirac_held_quiet_charge_zero S x a b k p hp i,mul_zero]

theorem actual_covariant_held_scalar_generator_vacuum_charge_zero
    {κ : Type*} [Fintype κ] [DecidableEq κ] (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) (k : κ→ℝ) :
    let U := actualCovariantBodyFrame S x a b
    let A := Uᵀ*actualCovariantMountGenerator S x a b Y*U
    let e := fun p : κ×M => actualCovariantMatterEnergy S x a b (k p.1) p.2
    let r := actualCovariantScalarNormalization S x a b k
    (∑ t : κ, ∑ i : M, ∑ j : M, ((A i j:ℝ):ℂ)*
      scalarCovariantNeutralCharge e r (t,i) (t,j) vacuum (0:Occupation ((κ×M)⊕(κ×M))))=0 := by
  intro U A e r
  simp only [scalar_covariant_quiet_matrix_element_zero,mul_zero,Finset.sum_const_zero]

#print axioms actual_covariant_held_dirac_generator_vacuum_charge_zero
#print axioms actual_covariant_held_scalar_generator_vacuum_charge_zero
#print axioms actual_covariant_held_generator_positive_semidefinite
#print axioms actual_covariant_held_generator_integral_in_positive_frame
end SAQG.Full.Dynamics
