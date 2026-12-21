import Dynamics.DoubleArmFirstExcitedPhysical
import Dynamics.DoubleArmComplex

/-! No real-state restriction is hidden in the two lowest physical
levels: both Rayleigh bounds apply on the complexified Schwinger space
and are attained by the same original real eigenvectors. -/
noncomputable section
open Matrix
namespace SAQG.Full.Dynamics.DoubleArm
set_option maxHeartbeats 1200000

def magneticComplexify (v : State N) : ComplexState N := fun i=>(v i:ℂ)

private theorem real_embed_norm (v : State N) :
    complexNormSq (magneticComplexify v)=normSq v := by
  rw [complex_norm_parts]
  simp [magneticComplexify,normSq]

private theorem real_embed_mulVec (H : RealLoad N) (v : State N) :
    complexLoad H *ᵥ magneticComplexify v=magneticComplexify (H *ᵥ v) := by
  funext i
  unfold magneticComplexify complexLoad Matrix.mulVec dotProduct
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]

private theorem real_embed_eigen (H : RealLoad N) (E : ℝ) (v : State N)
    (h : H *ᵥ v=E • v) :
    complexLoad H *ᵥ magneticComplexify v=(E:ℂ) • magneticComplexify v := by
  rw [real_embed_mulVec,h]
  funext i
  simp [magneticComplexify,Complex.ofReal_mul]

private theorem complex_orthogonal_real_parts (g : State N) (v : ComplexState N)
    (h : (fun i=>star (magneticComplexify g i))⬝ᵥv=0) :
    g⬝ᵥ(fun i=>(v i).re)=0 ∧ g⬝ᵥ(fun i=>(v i).im)=0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  constructor
  · simpa only [dotProduct,Complex.re_sum,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
      magneticComplexify,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero,Complex.zero_re] using hr
  · simpa only [dotProduct,Complex.im_sum,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      magneticComplexify,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,add_zero,Complex.zero_im] using hi

theorem actual_physical_two_lowest_complex (P : GuideSupport) (N : ℕ)
    (ν L X a b ħ Ω : ℝ) (hN : 0 < N) (hħ : 0<ħ) (hΩ : 0<Ω) :
    let H := loadHamiltonian P N ν L X a b ħ Ω
    ∃ E₀ E₁ : ℝ, ∃ g f : ComplexState N,
      E₀<E₁ ∧ complexNormSq g=1 ∧ complexNormSq f=1 ∧ (fun i=>star (g i))⬝ᵥf=0 ∧
      complexLoad H *ᵥ g=(E₀:ℂ) • g ∧ complexLoad H *ᵥ f=(E₁:ℂ) • f ∧
      (∀ v : ComplexState N,(complexEnergy H v).im=0 ∧ E₀*complexNormSq v ≤ (complexEnergy H v).re) ∧
      ∀ v : ComplexState N,(fun i=>star (g i))⬝ᵥv=0 → E₁*complexNormSq v ≤ (complexEnergy H v).re := by
  intro H
  obtain ⟨E₀,E₁,g,f,hE,hg,hf,hOrth,hEig₀,hEig₁,hMin₀,hMin₁⟩ :=
    actual_physical_two_lowest P N ν L X a b ħ Ω hN hħ hΩ
  refine ⟨E₀,E₁,magneticComplexify g,magneticComplexify f,hE,by rw [real_embed_norm,hg],
    by rw [real_embed_norm,hf],?_,real_embed_eigen H E₀ g hEig₀,real_embed_eigen H E₁ f hEig₁,?_,?_⟩
  · have E' := congrArg (fun t : ℝ=>(t:ℂ)) hOrth
    simpa [dotProduct,magneticComplexify,Complex.ofReal_sum,Complex.ofReal_mul] using E'
  · intro v
    refine ⟨complex_energy_im_vanishes H (loadHamiltonian_symmetric P N ν L X a b ħ Ω) v,?_⟩
    rw [complex_norm_parts,complex_energy_real_parts,mul_add]
    exact add_le_add (hMin₀ _) (hMin₀ _)
  · intro v hv
    obtain ⟨hR,hI⟩ := complex_orthogonal_real_parts g v hv
    rw [complex_norm_parts,complex_energy_real_parts,mul_add]
    exact add_le_add (hMin₁ _ hR) (hMin₁ _ hI)

#print axioms actual_physical_two_lowest_complex
end SAQG.Full.Dynamics.DoubleArm
