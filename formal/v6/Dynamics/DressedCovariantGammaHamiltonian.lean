import Dynamics.DressedCovariantGammaCoefficients
import Dynamics.DressedMountHamiltonian

/-! Literal linear conjugation of the uncoupled regulated assembly.
The frozen commutator acts with the same generator but omits the
oscillator Hamiltonian. The two amplitudes are consequences of the
actual diagonal matter and quadratic mount operators. -/
noncomputable section
namespace SAQG.Full.Dynamics
open SAQG.Quantum DressedMountFock
open scoped TensorProduct
set_option maxHeartbeats 1300000

def covariantNumberDiagonal {A : Type*} (E : A→ℝ) : Module.End ℂ (A→₀ℂ) where
  toFun f := Finsupp.onFinset f.support (fun q => (E q:ℂ)*f q) (fun q hq => by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact hq (by rw [hz,mul_zero]))
  map_add' f g := by
    ext q
    simp [mul_add]
  map_smul' c f := by
    ext q
    simp <;> ring

theorem covariant_number_diagonal_entry {A : Type*} (E : A→ℝ) (f : A→₀ℂ) (n : A) :
    covariantNumberDiagonal E f n=(E n:ℂ)*f n := rfl

theorem covariant_number_diagonal_single {A : Type*} [DecidableEq A] (E : A→ℝ) (n : A) :
    covariantNumberDiagonal E (Finsupp.single n 1)=(E n:ℂ) • Finsupp.single n (1:ℂ) := by
  ext m
  rw [covariant_number_diagonal_entry,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : m=n
  · subst m; rfl
  · simp [Finsupp.single_eq_of_ne h]

theorem covariant_actual_mount_diagonal {A : Type*} [Fintype A] [DecidableEq A]
    (I Ω E₀ : ℝ) (hI : 0<I) (hΩ : 0<Ω) :
    (actualQuadraticMount I Ω E₀ : Module.End ℂ (State A)) =
      covariantNumberDiagonal (oscillatorEnergy (α:=A) Ω E₀) := by
  apply LinearMap.ext
  intro s
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add,hf,hg]
  | single n c =>
    have H : Finsupp.single n c=c • (ket n : State A) := by simp [ket]
    rw [H,map_smul,map_smul,actual_quantum_mount_number_energies I Ω E₀ hI hΩ,
      show (ket n : State A)=Finsupp.single n 1 from rfl,covariant_number_diagonal_single]

def covariantTensorHamiltonian {A B : Type*}
    (L : Module.End ℂ (A→₀ℂ)) (R : Module.End ℂ (B→₀ℂ)) :
    Module.End ℂ ((A→₀ℂ) ⊗[ℂ] (B→₀ℂ)) :=
  TensorProduct.map L LinearMap.id+TensorProduct.map LinearMap.id R

theorem covariant_tensor_hamiltonian_entry {A B : Type*}
    (L : Module.End ℂ (A→₀ℂ)) (R : Module.End ℂ (B→₀ℂ))
    (e : A→ℝ) (f : B→ℝ) (n : A) (m : B)
    (hL : ∀ X, L X n=(e n:ℂ)*X n) (hR : ∀ Y, R Y m=(f m:ℂ)*Y m)
    (v : (A→₀ℂ) ⊗[ℂ] (B→₀ℂ)) :
    covariantTensorEntry n m (covariantTensorHamiltonian L R v)=
      ((e n+f m:ℝ):ℂ)*covariantTensorEntry n m v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul X Y =>
    simp only [covariantTensorHamiltonian,LinearMap.add_apply,TensorProduct.map_tmul,
      LinearMap.id_apply,map_add,covariant_tensor_entry_tmul,hL,hR,Complex.ofReal_add]
    ring
  | add v w hv hw => simp only [map_add,hv,hw,mul_add]

def covariantConjugationJet {V : Type*} [AddCommGroup V] [Module ℂ V]
    (G H : Module.End ℂ V) : Module.End ℂ V :=
  Complex.I • (G.comp H-H.comp G)

theorem covariant_actual_commutator_entry {A B : Type*} [DecidableEq A] [DecidableEq B]
    (G : Module.End ℂ ((A→₀ℂ) ⊗[ℂ] (B→₀ℂ)))
    (e : A→ℝ) (f : B→ℝ) (n₀ n : A) (m₀ m : B) :
    let H := covariantTensorHamiltonian (covariantNumberDiagonal e) (covariantNumberDiagonal f)
    let v₀ := Finsupp.single n₀ (1:ℂ) ⊗ₜ[ℂ] Finsupp.single m₀ (1:ℂ)
    covariantTensorEntry n m (covariantConjugationJet G H v₀)=
      (-Complex.I*((e n+f m-(e n₀+f m₀):ℝ):ℂ)) *
        covariantTensorEntry n m (G v₀) := by
  intro H v₀
  have h0 : H v₀=(((e n₀+f m₀:ℝ):ℂ)) • v₀ := by
    unfold H v₀ covariantTensorHamiltonian
    simp only [LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.id_apply,
      covariant_number_diagonal_single,TensorProduct.smul_tmul',TensorProduct.tmul_smul,
      Complex.ofReal_add]
    rw [← TensorProduct.add_tmul,← add_smul]
  have hE := covariant_tensor_hamiltonian_entry (covariantNumberDiagonal e) (covariantNumberDiagonal f)
    e f n m (fun X => covariant_number_diagonal_entry e X n)
    (fun Y => covariant_number_diagonal_entry f Y m) (G v₀)
  change covariantTensorEntry n m (H (G v₀)) = _ at hE
  have hJet : covariantConjugationJet G H v₀ =
      Complex.I • (G (H v₀)-H (G v₀)) := rfl
  simp only [hJet,h0,map_smul,map_sub,smul_eq_mul,hE,Complex.ofReal_sub,Complex.ofReal_add]
  ring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "M" => (ι×Copy)
local notation "K" => (κ×M)
local notation "Site" => (K⊕K)
local notation "N" => Occupation (OctetMountIndex ι)

def actualCovariantScalarNumberEnergy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (n : Occupation Site) : ℝ :=
  ∑ p : K, ((n (.inl p):ℝ)+(n (.inr p):ℝ))*actualCovariantMatterEnergy S x a b (k p.1) p.2

def actualCovariantDiracNumberEnergy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (n : DressedFiniteSea.Occup Site) : ℝ :=
  ∑ p : K, ((if n (.inl p)=true then actualCovariantMatterEnergy S x a b (k p.1) p.2 else 0)+
    (if n (.inr p)=false then actualCovariantMatterEnergy S x a b (k p.1) p.2 else 0))

theorem actual_covariant_scalar_quiet_energy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ) :
    actualCovariantScalarNumberEnergy S x a b k 0=0 := by
  simp [actualCovariantScalarNumberEnergy]

theorem actual_covariant_dirac_quiet_energy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ) :
    actualCovariantDiracNumberEnergy S x a b k (DressedFiniteSea.quiet K)=0 := by
  simp [actualCovariantDiracNumberEnergy,DressedFiniteSea.quiet]

theorem actual_covariant_scalar_pair_energy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (t : κ) (i j : M) :
    actualCovariantScalarNumberEnergy S x a b k (covariantScalarPairOccupation (t,i,j)) =
      actualCovariantPairGap S x a b (k t) i j := by
  simp only [actualCovariantScalarNumberEnergy,covariantScalarPairOccupation,actualCovariantPairGap,
    oneQuantum,Pi.add_apply,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,ite_false,
    zero_add,add_zero]
  push_cast
  simp only [add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem actual_covariant_dirac_pair_energy (S : SpectralPort ι) (x a b : ℝ) (k : κ→ℝ)
    (t : κ) (i j : M) :
    actualCovariantDiracNumberEnergy S x a b k (covariantDiracPairOccupation (t,i,j)) =
      actualCovariantPairGap S x a b (k t) i j := by
  let e : K→ℝ := fun p => actualCovariantMatterEnergy S x a b (k p.1) p.2
  have hp (r : K) : DressedFiniteSea.particleHole K (t,i) (t,j) (.inl r)=true ↔ r=(t,i) := by
    unfold DressedFiniteSea.particleHole
    by_cases h : r=(t,i)
    · subst r; simp only [Function.update_self,eq_self]
    · rw [Function.update_of_ne (Sum.inl_injective.ne h),
        Function.update_of_ne (by simp : (Sum.inl r : Site)≠Sum.inr (t,j))]
      change (false=true) ↔ r=(t,i)
      simp [h]
  have hh (r : K) : DressedFiniteSea.particleHole K (t,i) (t,j) (.inr r)=false ↔ r=(t,j) := by
    unfold DressedFiniteSea.particleHole
    rw [Function.update_of_ne (by simp : (Sum.inr r : Site)≠Sum.inl (t,i))]
    by_cases h : r=(t,j)
    · subst r; simp only [Function.update_self,eq_self]
    · rw [Function.update_of_ne (Sum.inr_injective.ne h)]
      change (true=false) ↔ r=(t,j)
      simp [h]
  change (∑ r, ((if DressedFiniteSea.particleHole K (t,i) (t,j) (.inl r)=true then e r else 0)+
    (if DressedFiniteSea.particleHole K (t,i) (t,j) (.inr r)=false then e r else 0)))=e (t,i)+e (t,j)
  simp_rw [hp,hh]
  simp [Finset.sum_add_distrib]

theorem actual_covariant_mount_excitation (Ω E₀ : ℝ) (n : N) :
    oscillatorEnergy Ω E₀ n - oscillatorEnergy Ω E₀ (0:N) = (quanta n:ℝ)*Ω := by
  simp only [oscillatorEnergy,vacuum_quanta,Nat.cast_zero]
  ring

#print axioms covariant_actual_mount_diagonal
#print axioms covariant_tensor_hamiltonian_entry
#print axioms covariant_actual_commutator_entry
#print axioms actual_covariant_scalar_pair_energy
#print axioms actual_covariant_dirac_pair_energy
#print axioms actual_covariant_mount_excitation
end SAQG.Full.Dynamics
