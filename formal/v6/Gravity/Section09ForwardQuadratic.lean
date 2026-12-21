import Gravity.Section09TransportedBlend
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform second-order control of the genuine forward blended pullback
on compact convex first-jet cells. The exterior is independent. The
coordinate derivative is the actual Jacobian of the moving φ, not fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set Filter Matrix
open scoped Topology BigOperators ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection

private theorem uniform_quadratic_of_contDiff_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E→F) (hf : ContDiff ℝ 2 f) (K : Set E)
    (hK : IsCompact K) (cK : Convex ℝ K) :
    ∃ C≥(0:ℝ),∀ x y, x∈K → y∈K →
      ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ C*‖y-x‖^2 := by
  have dd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have ddd : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (dd.fderiv_right (m:=0) (by norm_num)).continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ f)) ddd.continuousOn
  let C := max B 0
  have cn : 0≤C := le_max_right _ _
  have D (p : E) (hp : p∈K) : ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C := (hB p hp).trans (le_max_left _ _)
  have Lip (x y : E) (hx : x∈K) (hy : y∈K) : ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ C*‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f:=fderiv ℝ f) (f':=fderiv ℝ (fderiv ℝ f)) (C:=C)
      (fun p _=>(dd.differentiable (by norm_num) p).hasFDerivAt.hasFDerivWithinAt) D cK hx hy
  refine ⟨C,cn,?_⟩
  intro x y hx hy
  let R := fun p=> f p-fderiv ℝ f x p
  let I := segment ℝ x y
  have Isub : I⊆K := cK.segment_subset hx hy
  have dR (p : E) (_ : p∈I) : HasFDerivWithinAt R (fderiv ℝ f p-fderiv ℝ f x) I p := by
    have Dp : HasFDerivAt f (fderiv ℝ f p) p := (hf.differentiable (by norm_num) p).hasFDerivAt
    have Dx : HasFDerivAt (fderiv ℝ f x) (fderiv ℝ f x) p := (fderiv ℝ f x).hasFDerivAt
    exact (Dp.fun_sub Dx).hasFDerivWithinAt
  have bR (p : E) (hp : p∈I) : ‖fderiv ℝ f p-fderiv ℝ f x‖ ≤ C*‖y-x‖ :=
    (Lip x p hx (Isub hp)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hp) cn)
  have L : ‖R y-R x‖ ≤ (C*‖y-x‖)*‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s:=I) (f:=R)
      (f':=fun p=>fderiv ℝ f p-fderiv ℝ f x)
      dR bR (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have id : R y-R x=f y-f x-fderiv ℝ f x (y-x) := by
    simp only [R,map_sub]
    abel
  rw [id] at L
  simpa only [mul_assoc,pow_two] using L

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev ForwardPhysicalJet (H : Type*) := H × ((Fin 4→Fin 4→ℝ) × (ℝ×ℝ))

def physicalForwardJet
    (φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ)
    (g b : H→MaterialSmallMatrix) (q : H) (i j : Fin 4) : ForwardPhysicalJet H :=
  (φ q,(fun a k=>actualMaterialCoordinateJacobian φ d e q a k),(g q i j,b q i j))

/-- Literal finite-jet expression for the forward residual at the row
(i,j); the full column pair of the nonconstant φ is part of the input. -/
def physicalForwardJetResidual (χ : H→ℝ) (h : H→MaterialSmallMatrix)
    (i j : Fin 4) (a : ForwardPhysicalJet H) : ℝ :=
  χ a.1*a.2.2.1+(1-χ a.1)*a.2.2.2-
    ∑ k,∑ l,a.2.1 k i*a.2.1 l j*h a.1 k l

theorem original_physical_forward_jet_residual_is_literal
    (χ : H→ℝ) (h g b : H→MaterialSmallMatrix)
    (φ : H→H) (d : Fin 4→H) (e : Fin 4→H→L[ℝ]ℝ) (q : H) (i j : Fin 4) :
    (nativeTransportedBlend (χ∘φ) g b q-actualMaterialTensorPullback φ d e h q) i j =
      physicalForwardJetResidual χ h i j (physicalForwardJet φ d e g b q i j) := by
  simp [nativeTransportedBlend,actualMaterialTensorPullback,physicalForwardJetResidual,physicalForwardJet]

theorem original_physical_forward_jet_residual_C2
    (χ : H→ℝ) (h : H→MaterialSmallMatrix) (i j : Fin 4)
    (cχ : ContDiff ℝ 2 χ) (ch : ∀ k l,ContDiff ℝ 2 (fun x=>h x k l)) :
    ContDiff ℝ 2 (physicalForwardJetResidual χ h i j) := by
  have A : ContDiff ℝ 2 (fun a : ForwardPhysicalJet H => χ a.1) := cχ.comp contDiff_fst
  have G : ContDiff ℝ 2 (fun a : ForwardPhysicalJet H => a.2.2.1) := contDiff_fst.comp contDiff_snd.snd
  have B : ContDiff ℝ 2 (fun a : ForwardPhysicalJet H => a.2.2.2) := contDiff_snd.comp contDiff_snd.snd
  have J (a k : Fin 4) : ContDiff ℝ 2 (fun x : ForwardPhysicalJet H=>x.2.1 a k) :=
    (contDiff_apply_apply ℝ a k).comp contDiff_snd.fst
  have P : ContDiff ℝ 2 (fun a : ForwardPhysicalJet H=>∑ k,∑ l,a.2.1 k i*a.2.1 l j*h a.1 k l) := by
    apply ContDiff.sum
    intro k _
    apply ContDiff.sum
    intro l _
    exact ((J k i).mul (J l j)).mul ((ch k l).comp contDiff_fst)
  exact ((A.mul G).add ((contDiff_const.sub A).mul B)).sub P

theorem original_physical_forward_uniform_first_jet_quadratic
    (χ : H→ℝ) (h : H→MaterialSmallMatrix) (i j : Fin 4)
    (cχ : ContDiff ℝ 2 χ) (ch : ∀ k l,ContDiff ℝ 2 (fun x=>h x k l))
    (K : Set (ForwardPhysicalJet H)) (hK : IsCompact K) (cK : Convex ℝ K) :
    ∃ C≥(0:ℝ),∀ x y,x∈K → y∈K →
      ‖physicalForwardJetResidual χ h i j y-physicalForwardJetResidual χ h i j x-
        fderiv ℝ (physicalForwardJetResidual χ h i j) x (y-x)‖ ≤ C*‖y-x‖^2 :=
  uniform_quadratic_of_contDiff_two _ (original_physical_forward_jet_residual_C2 χ h i j cχ ch) K hK cK

section Prolongation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The next spatial direction is evaluated on the true enlarged jet
(state value and derivative in that direction). Cycling this operation
adds one finite derivative order, with no coordinate-free formal jets. -/
def physicalForwardProlong (f : E→ℝ) (p : E×E) : ℝ :=
  fderiv ℝ f p.1 p.2

theorem original_forward_prolong_is_actual_spatial_derivative
    (f : E→ℝ) (z : H→E) (q a : H)
    (hf : DifferentiableAt ℝ f (z q)) (hz : DifferentiableAt ℝ z q) :
    fderiv ℝ (f∘z) q a =
      physicalForwardProlong f (z q,fderiv ℝ z q a) := by
  rw [(hf.hasFDerivAt.comp q hz.hasFDerivAt).fderiv]
  rfl

theorem original_forward_prolong_preserves_finite_smoothness
    (f : E→ℝ) (k : ℕ) (hf : ContDiff ℝ (k+1) f) :
    ContDiff ℝ k (physicalForwardProlong f) := by
  have hD : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (hD.comp contDiff_fst).clm_apply contDiff_snd

theorem original_forward_prolong_uniform_quadratic
    (f : E→ℝ) (hf : ContDiff ℝ 3 f) (K : Set (E×E))
    (hK : IsCompact K) (cK : Convex ℝ K) :
    ∃ C≥(0:ℝ),∀ x y,x∈K → y∈K →
      ‖physicalForwardProlong f y - physicalForwardProlong f x -
        fderiv ℝ (physicalForwardProlong f) x (y-x)‖ ≤ C*‖y-x‖^2 := by
  exact uniform_quadratic_of_contDiff_two _ 
    (original_forward_prolong_preserves_finite_smoothness f 2 (hf.of_le (by norm_num))) K hK cK

end Prolongation

section IteratedProlongation

universe u
def PhysicalJetTower (E : Type u) : ℕ→Type u
  | 0 => E
  | k+1 => PhysicalJetTower E k×PhysicalJetTower E k

instance physicalJetTowerNorm (E : Type u) [NormedAddCommGroup E] :
    (k : ℕ) → NormedAddCommGroup (PhysicalJetTower E k)
  | 0 => ‹NormedAddCommGroup E›
  | k+1 => @Prod.normedAddCommGroup _ _ (physicalJetTowerNorm E k) (physicalJetTowerNorm E k)

instance physicalJetTowerSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → NormedSpace ℝ (PhysicalJetTower E k)
  | 0 => ‹NormedSpace ℝ E›
  | k+1 => @Prod.normedSpace ℝ _ _ _ _ _ (physicalJetTowerSpace E k) (physicalJetTowerSpace E k)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalSpatialJet (z : H→E) (d : ℕ→H) : (k : ℕ) → H→PhysicalJetTower E k
  | 0 => z
  | k+1 => fun q=>(physicalSpatialJet z d k q, fderiv ℝ (physicalSpatialJet z d k) q (d k))

def physicalProlongationTower (f : E→ℝ) : (k : ℕ) → PhysicalJetTower E k→ℝ
  | 0 => f
  | k+1 => physicalForwardProlong (physicalProlongationTower f k)

def physicalOrderedSpatial (f : H→ℝ) (d : ℕ→H) : ℕ→H→ℝ
  | 0 => f
  | k+1 => fun q=>fderiv ℝ (physicalOrderedSpatial f d k) q (d k)

theorem original_actual_spatial_jet_smooth
    (z : H→E) (d : ℕ→H) (hz : ContDiff ℝ ∞ z) (k : ℕ) :
    ContDiff ℝ ∞ (physicalSpatialJet z d k) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    have D : ContDiff ℝ ∞ (fderiv ℝ (physicalSpatialJet z d k)) := ih.fderiv_right (by simp)
    exact ih.prodMk (D.clm_apply contDiff_const)

theorem original_actual_prolongation_tower_smooth
    (f : E→ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (physicalProlongationTower f k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have D : ContDiff ℝ ∞ (fderiv ℝ (physicalProlongationTower f k)) := ih.fderiv_right (by simp)
    exact (D.comp contDiff_fst).clm_apply contDiff_snd

theorem original_prolongation_tower_is_actual_ordered_spatial
    (f : E→ℝ) (z : H→E) (d : ℕ→H)
    (hf : ContDiff ℝ ∞ f) (hz : ContDiff ℝ ∞ z) (k : ℕ) :
    physicalOrderedSpatial (f∘z) d k = physicalProlongationTower f k ∘ physicalSpatialJet z d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext q
    change fderiv ℝ (physicalOrderedSpatial (f∘z) d k) q (d k) = _
    rw [ih]
    exact original_forward_prolong_is_actual_spatial_derivative _ _ q (d k)
      ((ContDiff.differentiable (original_actual_prolongation_tower_smooth f hf k) (by simp)) (physicalSpatialJet z d k q))
      ((ContDiff.differentiable (original_actual_spatial_jet_smooth z d hz k) (by simp)) q)

theorem original_forward_all_order_spatial_uniform_quadratic
    (f : E→ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) (K : Set (PhysicalJetTower E k))
    (hK : IsCompact K) (cK : Convex ℝ K) :
    ∃ C≥(0:ℝ),∀ x y,x∈K → y∈K →
      ‖physicalProlongationTower f k y-physicalProlongationTower f k x-
        fderiv ℝ (physicalProlongationTower f k) x (y-x)‖ ≤ C*‖y-x‖^2 :=
  uniform_quadratic_of_contDiff_two _ ((original_actual_prolongation_tower_smooth f hf k).of_le (by simp)) K hK cK

end IteratedProlongation

#print axioms original_physical_forward_jet_residual_is_literal
#print axioms original_physical_forward_jet_residual_C2
#print axioms original_physical_forward_uniform_first_jet_quadratic
#print axioms original_forward_prolong_is_actual_spatial_derivative
#print axioms original_forward_prolong_uniform_quadratic
#print axioms original_prolongation_tower_is_actual_ordered_spatial
#print axioms original_forward_all_order_spatial_uniform_quadratic
end SAQG.Sections.Gravity.MaterialGramConnection
