import Release.MeasuredFirstBranch
import Dynamics.LoadedBranches
import Dynamics.LoadedBranchChart

/-! §30 (8114–8129). Re-expand the same real rank-one body in the
orthonormal frame at the chosen intercept. In this frame the unchanged
physical port has its actual *signed* entries; no absolute-value
replacement is made before projecting the eigenvector equation. -/
namespace SAQG.Full.Dynamics.MovingShearCentred
open SAQG.Quantum SAQG.Full.Dynamics.LoadedSecular
open SAQG.Full.Dynamics.LowestLoadedRayleigh SAQG.Release.MeasuredFirstBranch
open SAQG.Full.Dynamics.LowestLoadedChart SAQG.Full.Dynamics.LoadedBranches
open Matrix Set
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def higherReturn (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase (firstIndex S x hx),
    (loadedPort S x hx).p i / ((loadedPort S x hx).mass i-lowest S x-h)

def higherReturnSlope (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) (h : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase (firstIndex S x hx),
    (loadedPort S x hx).p i / ((loadedPort S x hx).mass i-lowest S x-h)^2

theorem intercept_distinct (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) :
    Function.Injective (loadedPort S x hx).mass := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    intro i j hij
    obtain ⟨a,rfl⟩ := (zeroLabels S hd).surjective i
    obtain ⟨b,rfl⟩ := (zeroLabels S hd).surjective j
    exact congrArg (zeroLabels S hd) (hd (by simpa only [labelled_zero_mass S hd] using hij))
  · exact loaded_simple S x hp hw hd

theorem intercept_projector_positive (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S)) (i : ι) :
    0 < (loadedPort S x hx).p i := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    obtain ⟨j,rfl⟩ := (zeroLabels S hd).surjective i
    have h := LoadedBranchChart.projector_zero S hw hd j
    rw [projector_eq S hw hd j le_rfl,physicalLabels,dite_eq_right (lt_irrefl _)] at h
    rw [h]
    exact hw j
  · exact loaded_projector_positive S x hp hw hd i

theorem intercept_lowest_strict (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (i : ι) (hi : i ≠ firstIndex S x hx) :
    lowest S x < (loadedPort S x hx).mass i := by
  rw [lowest_eq S x hx]
  exact (firstIndex_min S x hx i).lt_of_ne
    ((intercept_distinct S x hx hw hd).ne hi.symm)

/-- Coordinates of any actual eigenstate at the changed load, resolved
in the exact frame prepared at the intercept. -/
theorem centred_coordinate_equation (S : SpectralPort ι) (x τ : ℝ)
    (hx : 0 ≤ x) (hc : 0 ≤ x+τ) (k i : ι) :
    let y := eigenVec S (x+τ) hc k
    let e := spectralColumn S
    ((loadedPort S x hx).mass i-(loadedPort S (x+τ) hc).mass k) *
      frameCoord S x hx y i = -τ * frameCoord S x hx e i * (e ⬝ᵥ y) := by
  intro y e
  let U : Matrix ι ι ℝ := (loaded_posDef S x hx).isHermitian.eigenvectorUnitary
  have hU : U*Uᵀ = 1 := by
    rw [transpose_star_real]
    exact Unitary.coe_mul_star_self (loaded_posDef S x hx).isHermitian.eigenvectorUnitary
  have hD : Uᵀ*loadedSquaredMass S x*U = diagonal (loadedPort S x hx).mass :=
    support_orthonormal_diagonalization _ (loaded_posDef S x hx)
  have hDiag : Uᵀ*loadedSquaredMass S x = diagonal (loadedPort S x hx).mass*Uᵀ := by
    rw [← hD,Matrix.mul_assoc (Uᵀ*loadedSquaredMass S x) U Uᵀ,hU,Matrix.mul_one]
  have hUpdate : loadedSquaredMass S (x+τ) = loadedSquaredMass S x + τ • vecMulVec e e := by
    unfold loadedSquaredMass
    rw [add_smul,add_assoc]
  have hEy : loadedSquaredMass S (x+τ) *ᵥ y =
      ((loadedPort S (x+τ) hc).mass k) • y := by
    unfold y eigenVec
    rw [Matrix.IsHermitian.eigenvectorUnitary_col_eq]
    exact (loaded_posDef S (x+τ) hc).isHermitian.mulVec_eigenvectorBasis k
  have hUpdated :
      diagonal (loadedPort S x hx).mass *ᵥ (Uᵀ *ᵥ y) +
          (τ*(e ⬝ᵥ y)) • (Uᵀ *ᵥ e) =
        ((loadedPort S (x+τ) hc).mass k) • (Uᵀ *ᵥ y) := by
    have h := congrArg (fun v => Uᵀ *ᵥ v) hEy
    change Uᵀ *ᵥ (loadedSquaredMass S (x+τ) *ᵥ y) =
      Uᵀ *ᵥ (((loadedPort S (x+τ) hc).mass k) • y) at h
    rw [hUpdate,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,
      op_smul_eq_smul,smul_smul,Matrix.mulVec_add,Matrix.mulVec_smul,
      Matrix.mulVec_smul,Matrix.mulVec_mulVec,hDiag,← Matrix.mulVec_mulVec] at h
    exact h
  have h := congrFun hUpdated i
  rw [Pi.add_apply,Matrix.mulVec_diagonal] at h
  change _*frameCoord S x hx y i + (τ*(e ⬝ᵥ y))*frameCoord S x hx e i =
    _*frameCoord S x hx y i at h
  nlinarith only [h]

theorem centred_port_sq (S : SpectralPort ι) (x : ℝ) (hx : 0 ≤ x) (i : ι) :
    frameCoord S x hx (spectralColumn S) i ^ 2 = (loadedPort S x hx).p i := by
  rw [frameCoord_apply,loaded_weight_overlap,dotProduct_comm]

/-- Equation (pw:tomography) at an actual increment. It uses the
positive-load projection of the very same port and the expanded
eigenstate, rather than supposing the secular relation. -/
theorem original_centre_secular_tomography (S : SpectralPort ι) (B : BaseFirstTwo S)
    (x τ : ℝ) (hx : 0 ≤ x) (hτ : 0 < τ)
    (hw : ∀ i, 0 < S.w i) (hd : Function.Injective (baseGap S))
    (hwin : lowest S (x+τ) < (loadedPort S x hx).mass (secondIndex S B x hx)) :
    let h := lowest S (x+τ)-lowest S x
    chartWeight S B x/h-τ⁻¹ = higherReturn S x hx h ∧
    chartWeight S B (x+τ) * (τ^2*(chartWeight S B x/h^2+higherReturnSlope S x hx h)) = 1 := by
  intro h
  let c := x+τ
  have hc : 0 < c := add_pos_of_nonneg_of_pos hx hτ
  have hinc : x < c := by unfold c; linarith
  let j := firstIndex S x hx
  let k := firstIndex S c hc.le
  let y := eigenVec S c hc.le k
  let e := spectralColumn S
  let α := e ⬝ᵥ y
  let d := (loadedPort S x hx).mass
  let z := frameCoord S x hx y
  let b := frameCoord S x hx e
  have hL := lowest_eq S c hc.le
  have hX := lowest_eq S x hx
  have hh : 0 < h := sub_pos.mpr (lowest_strictMonoOn S B hw hd hx hc.le hinc)
  have hdiff (i : ι) : d i-lowest S c ≠ 0 := by
    by_cases hi : i = j
    · subst i
      change (loadedPort S x hx).mass (firstIndex S x hx)-lowest S c ≠ 0
      rw [← hX]
      exact (sub_ne_zero.mpr (ne_of_lt (sub_pos.mp hh)))
    · exact (sub_pos.mpr (hwin.trans_le ((secondIndex_spec S B x hx).2 i hi))).ne'
  have hEq (i : ι) : (d i-lowest S c)*z i = -τ*b i*α := by
    rw [hL]
    exact centred_coordinate_equation S x τ hx hc.le k i
  have hSol (i : ι) : z i = (-τ*b i*α)/(d i-lowest S c) :=
    (eq_div_iff (hdiff i)).2 (by rw [mul_comm]; exact hEq i)
  have hα : α ≠ 0 := by
    have hwk := loaded_projector_positive S c hc hw hd k
    rw [loaded_weight_overlap] at hwk
    exact fun h0 => by change α^2 > 0 at hwk; simp [h0] at hwk
  have hSum : α = (-τ*α)*∑ i, (loadedPort S x hx).p i/(d i-lowest S c) := by
    calc
      α = b ⬝ᵥ z := (frameCoord_dot S x hx e y).symm
      _ = _ := by
        unfold dotProduct
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hSol i,← centred_port_sq S x hx i]
        change b i*((-τ*b i*α)/(d i-lowest S c)) =
          (-τ*α)*(b i^2/(d i-lowest S c))
        ring
  have hProd : -τ*(∑ i, (loadedPort S x hx).p i/(d i-lowest S c)) = 1 := by
    apply mul_right_cancel₀ hα
    calc
      _ = (-τ*α)*∑ i, (loadedPort S x hx).p i/(d i-lowest S c) := by ring
      _ = _ := by rw [← hSum,one_mul]
  have hSec : (∑ i, (loadedPort S x hx).p i/(d i-lowest S c)) = -τ⁻¹ := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hτ.ne')
    rw [hProd,neg_mul_neg,mul_inv_cancel₀ hτ.ne']
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hSec
  have hLo : d j-lowest S c = -h := by
    change (loadedPort S x hx).mass (firstIndex S x hx)-lowest S c = _
    rw [← hX]
    unfold h c
    ring
  have hHigh : higherReturn S x hx h = ∑ i ∈ Finset.univ.erase j,
      (loadedPort S x hx).p i / (d i-lowest S c) := by
    unfold higherReturn
    apply Finset.sum_congr rfl
    intro i _
    change (loadedPort S x hx).p i / (d i-lowest S x-h) =
      (loadedPort S x hx).p i / (d i-lowest S c)
    congr 1
    unfold h c
    ring
  have hXW : chartWeight S B x = (loadedPort S x hx).p j :=
    chartWeight_eq S B x hx hw hd
  constructor
  · rw [hLo,div_neg] at hSec
    rw [hHigh,hXW]
    linarith only [hSec]
  have hUnit : z ⬝ᵥ z = 1 := by
    rw [show z ⬝ᵥ z = y ⬝ᵥ y from frameCoord_dot S x hx y y]
    simp [y,eigenVec_orthogonal]
  have hNorm : z ⬝ᵥ z = (τ^2*α^2) *
      ∑ i, (loadedPort S x hx).p i / (d i-lowest S c)^2 := by
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hSol i, ← centred_port_sq S x hx i]
    change ((-τ*b i*α)/(d i-lowest S c))*((-τ*b i*α)/(d i-lowest S c)) =
      (τ^2*α^2)*(b i^2/(d i-lowest S c)^2)
    field_simp [hdiff i]
  have hHigh' : higherReturnSlope S x hx h = ∑ i ∈ Finset.univ.erase j,
      (loadedPort S x hx).p i / (d i-lowest S c)^2 := by
    unfold higherReturnSlope
    apply Finset.sum_congr rfl
    intro i _
    change (loadedPort S x hx).p i / (d i-lowest S x-h)^2 =
      (loadedPort S x hx).p i / (d i-lowest S c)^2
    unfold h c
    congr 2 <;> ring
  have hW : chartWeight S B c = α^2 := by
    rw [chartWeight_eq S B c hc.le hw hd,loaded_weight_overlap]
  have hS : (∑ i, (loadedPort S x hx).p i / (d i-lowest S c)^2) =
      chartWeight S B x/h^2+higherReturnSlope S x hx h := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),hXW,hHigh',hLo]
    ring
  rw [hS] at hNorm
  change chartWeight S B c * _ = _
  rw [hW,← hUnit,hNorm]
  ring

#print axioms intercept_distinct
#print axioms intercept_projector_positive
#print axioms intercept_lowest_strict
#print axioms centred_coordinate_equation
#print axioms centred_port_sq
#print axioms original_centre_secular_tomography
end
end SAQG.Full.Dynamics.MovingShearCentred
