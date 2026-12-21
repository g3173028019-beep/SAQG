import Dynamics.DressedFluxGram
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! §18.04: the actual two-leg comparison for a positive outgoing impedance
in its orthonormal spectral coordinates. Pair indices are comparisons,
not additional dynamical modes. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix SAQG.Quantum
open scoped Matrix
set_option maxHeartbeats 1200000
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

def dressedPhi (S : SpectralPort ι) (t : ℝ) : ℝ :=
  ∑ i, S.p i/(S.mass i+t)

def dressedFluxScale (S : SpectralPort ι) (t : ℝ) : ℝ :=
  2*t*dressedPhi S t

abbrev FluxPairs (ι κ : Type*) := (ι×κ)×Fin 2

/-- Original reciprocal amplitude, with the two tied orientations
identified. The factor √2 is not an adjustable spectral weight. -/
def loadedFluxComparison (S : SpectralPort ι) (b : κ→ℝ) :
    Matrix (FluxPairs ι κ) κ ℝ :=
  fun q j =>
    if q.1.2=j then
      let Y := fluxProjection (S.mass q.1.1) (b j) (S.column q.1.1) 0
      Real.sqrt 2*(if q.2=0 then Y.1 else Y.2)
    else 0

theorem loadedFluxComparison_entries (S : SpectralPort ι) (b : κ→ℝ)
    (i : ι) (j : κ) (a : Fin 2) :
    loadedFluxComparison S b ((i,j),a) j =
      Real.sqrt 2*(if a=0 then (fluxProjection (S.mass i) (b j) (S.column i) 0).1
        else (fluxProjection (S.mass i) (b j) (S.column i) 0).2) := by
  simp [loadedFluxComparison]

private theorem gain_square (z : ℝ) :
    (Real.sqrt 2*z)*(Real.sqrt 2*z)=2*z^2 := by
  rw [←pow_two,mul_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]

private theorem loaded_comparison_pair_energy (S : SpectralPort ι) (b : κ→ℝ)
    (hb : ∀ j, 0<b j) (i : ι) (j : κ) :
    (∑ a : Fin 2, loadedFluxComparison S b ((i,j),a) j *
      loadedFluxComparison S b ((i,j),a) j) =
        2*(b j*S.p i/(S.mass i+b j)) := by
  have h := (fluxProjection_incident_work (S.mass i) (b j) (S.column i)
    (S.positive i) (hb j)).2
  simp only [Fin.sum_univ_two,loadedFluxComparison_entries,ite_true,ite_false,
    Fin.isValue,one_ne_zero]
  rw [gain_square,gain_square,←mul_add,h]
  rfl

theorem actual_loaded_flux_gram (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    (loadedFluxComparison S b)ᵀ*loadedFluxComparison S b =
      diagonal (fun j => dressedFluxScale S (b j)) := by
  classical
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  simp_rw [Fintype.sum_prod_type]
  by_cases h : j=k
  · subst k
    rw [Matrix.diagonal_apply_eq,dressedFluxScale,dressedPhi]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single j]
    · rw [loaded_comparison_pair_energy S b hb]
      ring
    · intro t _ ht
      simp [loadedFluxComparison,ht]
    · simp
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t=j
    · subst t
      simp [loadedFluxComparison,h]
    · simp [loadedFluxComparison,ht]

theorem dressedPhi_positive (S : SpectralPort ι) (t : ℝ) (ht : 0<t) :
    0<dressedPhi S t := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, 0<S.p i := by
    by_contra! h
    have hZ (j : ι) : S.p j=0 := le_antisymm (h j) (S.p_nonneg j)
    have hU := S.p_unit
    simp [hZ] at hU
  unfold dressedPhi
  exact Finset.sum_pos' (fun j _ => div_nonneg (S.p_nonneg j) (add_pos (S.positive j) ht).le)
    ⟨i,Finset.mem_univ _,div_pos hi (add_pos (S.positive i) ht)⟩

theorem dressedFluxScale_positive (S : SpectralPort ι) {t : ℝ} (ht : 0<t) :
    0<dressedFluxScale S t :=
  mul_pos (mul_pos (by norm_num) ht) (dressedPhi_positive S t ht)

theorem actual_loaded_flux_gram_positive (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    ((loadedFluxComparison S b)ᵀ*loadedFluxComparison S b).PosDef := by
  rw [actual_loaded_flux_gram S b hb,Matrix.posDef_diagonal_iff]
  exact fun j => dressedFluxScale_positive S (hb j)

def dressedFluxRoot (S : SpectralPort ι) (b : κ→ℝ) : Matrix κ κ ℝ :=
  diagonal (fun j => Real.sqrt (dressedFluxScale S (b j)))

def dressedFluxRootInv (S : SpectralPort ι) (b : κ→ℝ) : Matrix κ κ ℝ :=
  diagonal (fun j => (Real.sqrt (dressedFluxScale S (b j)))⁻¹)

theorem actual_loaded_flux_root_square (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    dressedFluxRoot S b*dressedFluxRoot S b=(loadedFluxComparison S b)ᵀ*loadedFluxComparison S b := by
  rw [actual_loaded_flux_gram S b hb,dressedFluxRoot,Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  rw [←pow_two,Real.sq_sqrt (dressedFluxScale_positive S (hb j)).le]

theorem actual_loaded_flux_root_positive (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    (dressedFluxRoot S b).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (fun j => Real.sqrt_pos.2 (dressedFluxScale_positive S (hb j)))

theorem actual_loaded_flux_root_inv (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    dressedFluxRoot S b*dressedFluxRootInv S b=1 := by
  rw [dressedFluxRoot,dressedFluxRootInv,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext j
  exact mul_inv_cancel₀ (Real.sqrt_pos.2 (dressedFluxScale_positive S (hb j))).ne'

def loadedFluxIsometry (S : SpectralPort ι) (b : κ→ℝ) : Matrix (FluxPairs ι κ) κ ℝ :=
  loadedFluxComparison S b*dressedFluxRootInv S b

theorem actual_loaded_flux_readout (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    (loadedFluxComparison S b)ᵀ*loadedFluxIsometry S b=dressedFluxRoot S b := by
  rw [loadedFluxIsometry,←Matrix.mul_assoc,←actual_loaded_flux_root_square S b hb,
    Matrix.mul_assoc,actual_loaded_flux_root_inv S b hb,Matrix.mul_one]

theorem actual_loaded_flux_isometry (S : SpectralPort ι) (b : κ→ℝ) (hb : ∀ j, 0<b j) :
    (loadedFluxIsometry S b)ᵀ*loadedFluxIsometry S b=1 := by
  have hT : (dressedFluxRootInv S b)ᵀ=dressedFluxRootInv S b := by
    simp [dressedFluxRootInv]
  change (loadedFluxComparison S b*dressedFluxRootInv S b)ᵀ*loadedFluxIsometry S b=1
  rw [Matrix.transpose_mul,Matrix.mul_assoc,hT,actual_loaded_flux_readout S b hb]
  exact mul_eq_one_comm.mp (actual_loaded_flux_root_inv S b hb)

#print axioms actual_loaded_flux_gram
#print axioms actual_loaded_flux_gram_positive
#print axioms actual_loaded_flux_root_square
#print axioms actual_loaded_flux_readout
#print axioms actual_loaded_flux_isometry
end SAQG.Full.Dynamics
