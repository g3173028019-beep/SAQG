import Dynamics.DressedCovariantScalarGamma
import Dynamics.DressedGraphRecoil
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! The coefficients below are literal evaluations of the covariant
generator's true tensor-product vacuum graph. The occupation labels are
injective; the finite j≤2 band comes from the operator's quadratic
action, not from imposing a cutoff on its oscillator. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum DressedMountFock
open scoped TensorProduct
set_option maxHeartbeats 1200000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)

def covariantTensorEntry {A B : Type*} (n : A) (m : B) :
    (A→₀ℂ) ⊗[ℂ] (B→₀ℂ) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map (Finsupp.lapply n) (Finsupp.lapply m))

theorem covariant_tensor_entry_tmul {A B : Type*} (n : A) (m : B)
    (f : A→₀ℂ) (g : B→₀ℂ) :
    covariantTensorEntry n m (f ⊗ₜ[ℂ] g) = f n*g m := by
  simp only [covariantTensorEntry,LinearMap.comp_apply,TensorProduct.map_tmul,
    Finsupp.lapply_apply,LinearEquiv.coe_coe,TensorProduct.lid_tmul,smul_eq_mul]

theorem covariant_finite_graph_coefficient {A B L : Type*} [Fintype L]
    (f : L → (A→₀ℂ)) (q : L→B) (hq : Function.Injective q)
    (n : A) (p : L) :
    covariantTensorEntry n (q p)
      (∑ j, f j ⊗ₜ[ℂ] (Finsupp.single (q j) 1))= f p n := by
  classical
  rw [map_sum,Finset.sum_eq_single p]
  · rw [covariant_tensor_entry_tmul,Finsupp.single_eq_same,mul_one]
  · intro j _ hj
    rw [covariant_tensor_entry_tmul,Finsupp.single_eq_of_ne (Ne.symm (hq.ne hj)),mul_zero]
  · simp

def covariantScalarPairOccupation (p : κ×M×M) : Occupation Site :=
  oneQuantum (Sum.inl (p.1,p.2.1))+oneQuantum (Sum.inr (p.1,p.2.2))

private theorem scalar_covariant_pair_left_occupation {ν : Type*} [DecidableEq ν]
    (i j t : ν) :
    (oneQuantum (Sum.inl i)+oneQuantum (Sum.inr j) : Occupation (ν⊕ν)) (Sum.inl t)=
      if t=i then 1 else 0 := by simp [oneQuantum,Pi.add_apply]

private theorem scalar_covariant_pair_right_occupation {ν : Type*} [DecidableEq ν]
    (i j t : ν) :
    (oneQuantum (Sum.inl i)+oneQuantum (Sum.inr j) : Occupation (ν⊕ν)) (Sum.inr t)=
      if t=j then 1 else 0 := by simp [oneQuantum,Pi.add_apply]

theorem covariant_scalar_pair_occupation_injective :
    Function.Injective (covariantScalarPairOccupation (κ:=κ) (ι:=ι)) := by
  rintro ⟨t,i,j⟩ ⟨u,r,s⟩ he
  have hL := congrFun he (Sum.inl (t,i))
  have hR := congrFun he (Sum.inr (t,j))
  change (oneQuantum (Sum.inl (t,i))+oneQuantum (Sum.inr (t,j)) : Occupation Site) (Sum.inl (t,i)) =
    (oneQuantum (Sum.inl (u,r))+oneQuantum (Sum.inr (u,s)) : Occupation Site) (Sum.inl (t,i)) at hL
  change (oneQuantum (Sum.inl (t,i))+oneQuantum (Sum.inr (t,j)) : Occupation Site) (Sum.inr (t,j)) =
    (oneQuantum (Sum.inl (u,r))+oneQuantum (Sum.inr (u,s)) : Occupation Site) (Sum.inr (t,j)) at hR
  simp only [scalar_covariant_pair_left_occupation,scalar_covariant_pair_right_occupation,
    ite_eq_left rfl] at hL hR
  have h₁ : (t,i)=(u,r) := by by_contra h; simp [h] at hL
  have h₂ : (t,j)=(u,s) := by by_contra h; simp [h] at hR
  have ht : t=u := congrArg Prod.fst h₁
  have hi : i=r := congrArg Prod.snd h₁
  have hj : j=s := congrArg Prod.snd h₂
  subst u
  subst r
  subst s
  rfl

private theorem covariant_sea_positive_occupation {ν : Type*} [DecidableEq ν]
    (p h r : ν) :
    DressedFiniteSea.particleHole ν p h (Sum.inl r)=true ↔ r=p := by
  unfold DressedFiniteSea.particleHole
  by_cases hr : r=p
  · subst r; simp only [Function.update_self,eq_self]
  · rw [Function.update_of_ne (Sum.inl_injective.ne hr),
        Function.update_of_ne (by simp : (Sum.inl r : ν⊕ν)≠Sum.inr h)]
    change (false=true) ↔ r=p
    simp [hr]

private theorem covariant_sea_negative_occupation {ν : Type*} [DecidableEq ν]
    (p h r : ν) :
    DressedFiniteSea.particleHole ν p h (Sum.inr r)=false ↔ r=h := by
  unfold DressedFiniteSea.particleHole
  rw [Function.update_of_ne (by simp : (Sum.inr r : ν⊕ν)≠Sum.inl p)]
  by_cases hr : r=h
  · subst r; simp only [Function.update_self,eq_self]
  · rw [Function.update_of_ne (Sum.inr_injective.ne hr)]
    change (true=false) ↔ r=h
    simp [hr]

def covariantDiracPairOccupation (p : κ×M×M) : DressedFiniteSea.Occup Site :=
  DressedFiniteSea.particleHole K (p.1,p.2.1) (p.1,p.2.2)

theorem covariant_dirac_pair_occupation_injective :
    Function.Injective (covariantDiracPairOccupation (κ:=κ) (ι:=ι)) := by
  rintro ⟨t,i,j⟩ ⟨u,r,s⟩ he
  have hL : covariantDiracPairOccupation (u,r,s) (Sum.inl (t,i))=true := by
    rw [← he]
    exact (covariant_sea_positive_occupation (t,i) (t,j) (t,i)).2 rfl
  have hR : covariantDiracPairOccupation (u,r,s) (Sum.inr (t,j))=false := by
    rw [← he]
    exact (covariant_sea_negative_occupation (t,i) (t,j) (t,j)).2 rfl
  have h₁ := (covariant_sea_positive_occupation (u,r) (u,s) (t,i)).1 hL
  have h₂ := (covariant_sea_negative_occupation (u,r) (u,s) (t,j)).1 hR
  have ht : t=u := congrArg Prod.fst h₁
  have hi : i=r := congrArg Prod.snd h₁
  have hj : j=s := congrArg Prod.snd h₂
  subst u
  subst r
  subst s
  rfl

theorem actual_covariant_scalar_gamma_is_tensor_entry (S : SpectralPort ι)
    (x a b I Ω : ℝ) (k : κ→ℝ) (t : κ) (i j : M) (n : Occupation (OctetMountIndex ι)) :
    covariantTensorEntry n (covariantScalarPairOccupation (t,i,j))
      (actualCovariantMountedScalarGenerator S x a b I Ω k (vacuum ⊗ₜ[ℂ] vacuum)) =
    actualCovariantScalarPairState S x a b I Ω k t i j n := by
  rw [actual_covariant_scalar_generator_on_true_product_vacuum]
  simpa only [Fintype.sum_prod_type,covariantScalarPairOccupation,scalarCovariantPairKet,ket] using
    covariant_finite_graph_coefficient
      (fun p : κ×M×M => actualCovariantScalarPairState S x a b I Ω k p.1 p.2.1 p.2.2)
      covariantScalarPairOccupation covariant_scalar_pair_occupation_injective n (t,i,j)

theorem actual_covariant_dirac_gamma_is_tensor_entry (S : SpectralPort ι)
    (x a b I Ω : ℝ) (k : κ→ℝ) (ord : Site≃Fin (Fintype.card Site))
    (π : κ≃κ) (hπ : ∀ t,k (π t)= -k t) (t : κ) (i j : M)
    (n : Occupation (OctetMountIndex ι)) :
    covariantTensorEntry n (covariantDiracPairOccupation (t,i,j))
      (actualCovariantMountedDiracGenerator S x a b I Ω k ord
        (vacuum ⊗ₜ[ℂ] DressedFiniteSea.ket (DressedFiniteSea.quiet K))) =
    actualCovariantDiracPairState S x a b I Ω k ord t i j n := by
  rw [actual_covariant_dirac_generator_on_true_product_vacuum S x a b I Ω k ord π hπ]
  simpa only [Fintype.sum_prod_type,covariantDiracPairOccupation,DressedFiniteSea.ket] using
    covariant_finite_graph_coefficient
      (fun p : κ×M×M => actualCovariantDiracPairState S x a b I Ω k ord p.1 p.2.1 p.2.2)
      covariantDiracPairOccupation covariant_dirac_pair_occupation_injective n (t,i,j)

def actualCovariantPairGap (S : SpectralPort ι) (x a b k : ℝ) (i j : M) : ℝ :=
  actualCovariantMatterEnergy S x a b k i + actualCovariantMatterEnergy S x a b k j

theorem actual_covariant_pair_gap_positive (S : SpectralPort ι) (x a b k : ℝ) (i j : M) :
    0 < actualCovariantPairGap S x a b k i j :=
  add_pos (actual_covariant_matter_energy_positive S x a b k i)
    (actual_covariant_matter_energy_positive S x a b k j)

def actualCovariantGamma (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (p : ActualMountSidebandLabel κ ι) : ℂ :=
  if p.1.1 then
    actualCovariantDiracPairState S x a b I Ω k ord p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (actualMountBoundedOccupation p.2)
  else
    actualCovariantScalarPairState S x a b I Ω k p.1.2.1 p.1.2.2.1 p.1.2.2.2
      (actualMountBoundedOccupation p.2)

def actualCovariantGammaWeight (S : SpectralPort ι) (x a b I Ω : ℝ) (k : κ→ℝ)
    (ord : Site≃Fin (Fintype.card Site)) (p : ActualMountSidebandLabel κ ι) : ℝ :=
  ‖actualCovariantGamma S x a b I Ω k ord p‖^2

def actualCovariantGammaGap (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (p : ActualMountSidebandLabel κ ι) : ℝ :=
  actualCovariantPairGap S x a b (k p.1.2.1) p.1.2.2.1 p.1.2.2.2

#print axioms covariant_finite_graph_coefficient
#print axioms covariant_scalar_pair_occupation_injective
#print axioms covariant_dirac_pair_occupation_injective
#print axioms actual_covariant_scalar_gamma_is_tensor_entry
#print axioms actual_covariant_dirac_gamma_is_tensor_entry
#print axioms actual_covariant_pair_gap_positive
end SAQG.Full.Dynamics
