import Dynamics.DressedMountQuadratic
import Dynamics.DressedMountMatterGraph
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! The genuine scalar contribution to the finite-mount sidebands.
Axial momenta are a finite set; a uniform drive is diagonal in that
label. Particle and antiparticle labels are distinct even at the same
body mode. The finite-particle algebraic domain suffices for the exact
action of the source's local quadratic insertion on the product vacuum. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum DressedMountFock
open scoped Matrix TensorProduct
set_option maxHeartbeats 1300000
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)

def scalarNumberField [Fintype ν] [DecidableEq ν] (r : ν→ℝ) (j : ν) :
    State (ν⊕ν) →ₗ[ℂ] State (ν⊕ν) :=
  (r j:ℂ) • (lowering (Sum.inl j)+raising (Sum.inr j))

def scalarNumberFieldAdjoint [Fintype ν] [DecidableEq ν] (r : ν→ℝ) (i : ν) :
    State (ν⊕ν) →ₗ[ℂ] State (ν⊕ν) :=
  (r i:ℂ) • (raising (Sum.inl i)+lowering (Sum.inr i))

theorem scalar_number_field_vacuum [Fintype ν] [DecidableEq ν] (r : ν→ℝ) (j : ν) :
    scalarNumberField r j vacuum=(r j:ℂ) • ket (oneQuantum (Sum.inr j)) := by
  simp [scalarNumberField,vacuum,raising_ket,lowering_ket]

theorem scalar_density_number_vacuum [Fintype ν] [DecidableEq ν] (r : ν→ℝ) (i j : ν) :
    scalarNumberFieldAdjoint r i (scalarNumberField r j vacuum)=
      ((r i:ℂ)*(r j:ℂ)) • (ket (oneQuantum (Sum.inl i)+oneQuantum (Sum.inr j))+
        (if i=j then vacuum else 0)) := by
  rw [scalar_number_field_vacuum,LinearMap.map_smul]
  have h0 : oneQuantum (Sum.inr j : ν⊕ν) (Sum.inl i)=0 := by simp [oneQuantum]
  simp only [scalarNumberFieldAdjoint,LinearMap.smul_apply,LinearMap.add_apply,
    raising_ket,lowering_ket,h0,Nat.cast_zero,zero_add,Real.sqrt_one,Complex.ofReal_one,
    one_smul,smul_smul,add_comm (oneQuantum (Sum.inr j : ν⊕ν)) (oneQuantum (Sum.inl i))]
  rw [mul_comm (r j:ℂ) (r i:ℂ)]
  by_cases h : i=j
  · subst j
    have h1 : oneQuantum (Sum.inr i : ν⊕ν) (Sum.inr i)=1 := by simp [oneQuantum]
    have hz : oneQuantum (Sum.inr i : ν⊕ν)-oneQuantum (Sum.inr i)=0 := by
      funext p
      exact Nat.sub_self _
    simp only [h1,hz,Nat.cast_one,Real.sqrt_one,Complex.ofReal_one,one_smul,ite_true,vacuum]
  · have hz : oneQuantum (Sum.inr j : ν⊕ν) (Sum.inr i)=0 := by simp [oneQuantum,h]
    simp only [hz,Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_smul,if_neg h,add_zero]

def scalarMountNormalization (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ) (j : κ×M) : ℝ :=
  (Real.sqrt (2*actualMountMatterEnergy S x a b (k j.1) j.2))⁻¹

def actualMountContactInSignedFrame (S : SpectralPort ι) (x a b σ : ℝ) (i j : M) :
    State (OctetMountIndex ι) →ₗ[ℂ] State (OctetMountIndex ι) :=
  let U := actualMountBodyFrame S x a b
  let V := actualDressedOctetPort S x a b
  ∑ u : M, ∑ v : M, ((U u i:ℂ)*(U v j:ℂ)) • physicalMountContact V σ u v

abbrev ScalarMatterState (κ ι : Type*) :=
  State ((κ×(ι×Copy))⊕(κ×(ι×Copy)))

abbrev ScalarMountState (κ ι : Type*) :=
  State (OctetMountIndex ι) ⊗[ℂ] ScalarMatterState κ ι

def actualMountedScalarInsertion (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) :
    ScalarMountState κ ι →ₗ[ℂ] ScalarMountState κ ι :=
  let r := scalarMountNormalization S x a b k
  let μ := actualMountBodyEigenvalue S x a b
  let σ := varianceScale I Ω
  ∑ t : κ, ∑ i : M, ∑ j : M,
    (Complex.I*((μ i:ℂ)-(μ j:ℂ))) •
      TensorProduct.map (actualMountContactInSignedFrame S x a b σ i j)
        ((scalarNumberFieldAdjoint r (t,i)).comp (scalarNumberField r (t,j)))

def actualScalarPairSidebandState (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (t : κ) (i j : M) : State (OctetMountIndex ι) :=
  let r := scalarMountNormalization S x a b k
  let μ := actualMountBodyEigenvalue S x a b
  (Complex.I*((μ i:ℂ)-(μ j:ℂ))*(r (t,i):ℂ)*(r (t,j):ℂ)) •
    actualMountContactInSignedFrame S x a b (varianceScale I Ω) i j vacuum

theorem actual_mounted_scalar_operator_on_true_product_vacuum
    (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ) :
    actualMountedScalarInsertion S x a b I Ω k (vacuum ⊗ₜ[ℂ] vacuum) =
      ∑ t : κ, ∑ i : M, ∑ j : M,
        actualScalarPairSidebandState S x a b I Ω k t i j ⊗ₜ[ℂ]
          ket (oneQuantum (Sum.inl (t,i))+oneQuantum (Sum.inr (t,j))) := by
  let r := scalarMountNormalization S x a b k
  let μ := actualMountBodyEigenvalue S x a b
  let σ := varianceScale I Ω
  unfold actualMountedScalarInsertion actualScalarPairSidebandState
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,TensorProduct.map_tmul,
    LinearMap.comp_apply,scalar_density_number_vacuum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j
    simp
  · have h' : (t,i)≠(t,j) := fun h₁ => h (congrArg Prod.snd h₁)
    simp only [if_neg h',add_zero,TensorProduct.tmul_smul,TensorProduct.smul_tmul',smul_smul,
      mul_assoc]

def actualScalarPairGap (S : SpectralPort ι) (x a b k : ℝ) (i j : M) : ℝ :=
  actualMountMatterEnergy S x a b k i+actualMountMatterEnergy S x a b k j

theorem actual_scalar_graph_pair_gap_positive (S : SpectralPort ι) (x a b k : ℝ) (i j : M) :
    0<actualScalarPairGap S x a b k i j :=
  add_pos (actual_mount_matter_energy_positive S x a b k i)
    (actual_mount_matter_energy_positive S x a b k j)

#print axioms scalar_density_number_vacuum
#print axioms actual_mounted_scalar_operator_on_true_product_vacuum
#print axioms actual_scalar_graph_pair_gap_positive
end SAQG.Full.Dynamics
