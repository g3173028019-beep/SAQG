import Dynamics.DressedCovariantGenerator
import Dynamics.DressedMountQuadratic
import Dynamics.DressedFockPairing

/-! §18.11: quantize the actual unsigned YYᵀ in the measured Mount
coordinates and solve the positive Sylvester equation in B's own
orthonormal eigenframe. This is not the signed frozen-contact graph. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => (ι×Copy)
local notation "Mount" => State (OctetMountIndex ι)

theorem actual_covariant_body_positive (S : SpectralPort ι) (x a b : ℝ) :
    (actualDressedOctetMagnitude S x a b).PosDef :=
  (actual_dressed_octet_positive_controls S x a b).1

def actualCovariantBodyMass (S : SpectralPort ι) (x a b : ℝ) : M→ℝ :=
  (actual_covariant_body_positive S x a b).isHermitian.eigenvalues

def actualCovariantBodyFrame (S : SpectralPort ι) (x a b : ℝ) : Matrix M M ℝ :=
  (actual_covariant_body_positive S x a b).isHermitian.eigenvectorUnitary

theorem actual_covariant_body_mass_positive (S : SpectralPort ι) (x a b : ℝ) (i : M) :
    0 < actualCovariantBodyMass S x a b i :=
  (actual_covariant_body_positive S x a b).eigenvalues_pos i

theorem actual_covariant_body_frame_orthogonal (S : SpectralPort ι) (x a b : ℝ) :
    let U := actualCovariantBodyFrame S x a b
    Uᵀ*U=1 ∧ U*Uᵀ=1 := by
  intro U
  have h : Uᵀ*U=1 := by
    rw [transpose_star_real]
    exact Unitary.coe_star_mul_self (actual_covariant_body_positive S x a b).isHermitian.eigenvectorUnitary
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem actual_covariant_body_frame_diagonal (S : SpectralPort ι) (x a b : ℝ) :
    let U := actualCovariantBodyFrame S x a b
    Uᵀ*actualDressedOctetMagnitude S x a b*U=diagonal (actualCovariantBodyMass S x a b) :=
  support_orthonormal_diagonalization _ (actual_covariant_body_positive S x a b)

theorem actual_covariant_held_generator_entry (S : SpectralPort ι) (x a b : ℝ)
    (Y : Matrix M Copy ℝ) (i j : M) :
    let U := actualCovariantBodyFrame S x a b
    let μ := actualCovariantBodyMass S x a b
    (Uᵀ*actualCovariantMountGenerator S x a b Y*U) i j =
      (Uᵀ*(Y*Yᵀ)*U) i j / (μ i+μ j) := by
  intro U μ
  let B := actualDressedOctetMagnitude S x a b
  let A := actualCovariantMountGenerator S x a b Y
  let D := diagonal μ
  let X := Uᵀ*A*U
  have hr : U*Uᵀ=1 := (actual_covariant_body_frame_orthogonal S x a b).2
  have hd : Uᵀ*B*U=D := actual_covariant_body_frame_diagonal S x a b
  have hL : Uᵀ*B=D*Uᵀ := by
    have h := congrArg (fun T : Matrix M M ℝ => T*Uᵀ) hd
    simpa only [Matrix.mul_assoc,hr,Matrix.mul_one] using h
  have hR : B*U=U*D := by
    have h := congrArg (fun T : Matrix M M ℝ => U*T) hd
    simpa only [← Matrix.mul_assoc,hr,Matrix.one_mul] using h
  have e₁ : Uᵀ*(A*B)*U=X*D := by
    calc
      _ = Uᵀ*A*(B*U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR]; simp only [X,Matrix.mul_assoc]
  have e₂ : Uᵀ*(B*A)*U=D*X := by
    calc
      _ = Uᵀ*B*A*U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL]; simp only [X,Matrix.mul_assoc]
  have hs : A*B+B*A=Y*Yᵀ := actual_covariant_mount_generator_sylvester S x a b Y
  have he : X*D+D*X=Uᵀ*(Y*Yᵀ)*U := by
    rw [← hs,Matrix.mul_add,Matrix.add_mul,e₁,e₂]
  have heij := congrArg (fun T : Matrix M M ℝ => T i j) he
  simp only [Matrix.add_apply,D,Matrix.mul_diagonal,Matrix.diagonal_mul] at heij
  change X i j = (Uᵀ*(Y*Yᵀ)*U) i j / (μ i+μ j)
  apply (eq_div_iff (add_pos (actual_covariant_body_mass_positive S x a b i)
    (actual_covariant_body_mass_positive S x a b j)).ne').2
  rw [← heij]
  ring

def physicalMountUnsignedGram (V : Matrix M Copy ℝ) (σ : ℝ) (i j : M) :
    Mount →ₗ[ℂ] Mount :=
  ∑ c : Copy, (physicalMountCoordinate V σ i c).comp (physicalMountCoordinate V σ j c)

def actualCovariantMountGramInFrame (S : SpectralPort ι) (x a b σ : ℝ) (i j : M) :
    Mount →ₗ[ℂ] Mount :=
  let U := actualCovariantBodyFrame S x a b
  let V := actualDressedOctetPort S x a b
  ∑ u : M, ∑ v : M, ((U u i:ℂ)*(U v j:ℂ)) • physicalMountUnsignedGram V σ u v

def actualCovariantMountOperator (S : SpectralPort ι) (x a b σ : ℝ) (i j : M) :
    Mount →ₗ[ℂ] Mount :=
  let μ := actualCovariantBodyMass S x a b
  (((μ i+μ j)⁻¹:ℝ):ℂ) • actualCovariantMountGramInFrame S x a b σ i j

theorem actual_covariant_mount_operator_solves_diagonal_sylvester (S : SpectralPort ι)
    (x a b σ : ℝ) (i j : M) :
    let μ := actualCovariantBodyMass S x a b
    ((μ i+μ j:ℝ):ℂ) • actualCovariantMountOperator S x a b σ i j =
      actualCovariantMountGramInFrame S x a b σ i j := by
  intro μ
  have h := (add_pos (actual_covariant_body_mass_positive S x a b i)
    (actual_covariant_body_mass_positive S x a b j)).ne'
  unfold actualCovariantMountOperator
  change ((μ i+μ j:ℝ):ℂ) •
    ((((μ i+μ j)⁻¹:ℝ):ℂ) • actualCovariantMountGramInFrame S x a b σ i j) = _
  rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ h,Complex.ofReal_one,one_smul]

private theorem unsigned_coordinate_vacuum_pair_no_higher (V : Matrix M Copy ℝ)
    (σ : ℝ) (i j : M) (c : Copy) (n : Occupation (OctetMountIndex ι)) (hn : 2 < quanta n) :
    physicalMountCoordinate V σ i c (physicalMountCoordinate V σ j c vacuum) n=0 := by
  have h0 : (0:Occupation (OctetMountIndex ι))≠n := by
    intro h
    rw [← h,vacuum_quanta] at hn
    omega
  have hi : oneQuantum (i,c)≠n := by
    intro h
    rw [← h,oneQuantum_quanta] at hn
    omega
  have hj : oneQuantum (j,c)≠n := by
    intro h
    rw [← h,oneQuantum_quanta] at hn
    omega
  have hij : oneQuantum (i,c)+oneQuantum (j,c)≠n := by
    intro h
    rw [← h,doubleQuantum_quanta] at hn
    omega
  rw [physical_mount_coordinate_product_vacuum]
  have e0 : (vacuum : Mount) n=0 := by
    simp [vacuum,ket,Finsupp.single_apply,h0,Ne.symm h0]
  have ei : (ket (oneQuantum (i,c)) : Mount) n=0 := by
    simp [ket,Finsupp.single_apply,hi,Ne.symm hi]
  have ej : (ket (oneQuantum (j,c)) : Mount) n=0 := by
    simp [ket,Finsupp.single_apply,hj,Ne.symm hj]
  have eij : (ket (oneQuantum (i,c)+oneQuantum (j,c)) : Mount) n=0 := by
    simp [ket,Finsupp.single_apply,hij,Ne.symm hij]
  by_cases h : i=j
  · simp only [ite_eq_left h,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,e0,ei,ej,eij,
      mul_zero,zero_add,add_zero]
  · simp only [ite_eq_right h,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.zero_apply,smul_eq_mul,
      e0,ei,ej,eij,mul_zero,zero_add,add_zero]

theorem actual_covariant_mount_operator_vacuum_no_higher (S : SpectralPort ι)
    (x a b σ : ℝ) (i j : M) (n : Occupation (OctetMountIndex ι)) (hn : 2 < quanta n) :
    actualCovariantMountOperator S x a b σ i j vacuum n=0 := by
  let ev : Mount →ₗ[ℂ] ℂ := Finsupp.lapply n
  change ev (actualCovariantMountOperator S x a b σ i j vacuum)=0
  simp only [actualCovariantMountOperator,actualCovariantMountGramInFrame,physicalMountUnsignedGram,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,map_sum,
    ev,Finsupp.lapply_apply,unsigned_coordinate_vacuum_pair_no_higher _ _ _ _ _ _ hn,
    Finset.sum_const_zero,smul_zero]

#print axioms actual_covariant_body_frame_diagonal
#print axioms actual_covariant_held_generator_entry
#print axioms actual_covariant_mount_operator_solves_diagonal_sylvester
#print axioms actual_covariant_mount_operator_vacuum_no_higher
end SAQG.Full.Dynamics
