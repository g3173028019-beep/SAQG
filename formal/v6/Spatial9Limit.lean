import Spatial9
open Matrix Filter Set
open scoped BigOperators Topology Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
open SAQG.Quantum.CompactReference
open SAQG.Sections.Gravity.MaterialGramProjection
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 2800
set_option autoImplicit false

theorem six_cont : Continuous six := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> simp [six] <;> fun_prop

theorem rhs_cont : Continuous (fun w : Normals × Time => rhs w.1 w.2) := by
  apply continuous_pi
  intro j
  simp only [rhs]
  fun_prop

theorem assemble_cont : Continuous (fun w : Time × Space => assemble w.1 w.2) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [assemble] <;> fun_prop

private theorem lift2 {X Y Z I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {l : Filter I} {x : I → X} {y : I → Y} {a : X} {b : Y}
    (f : X → Y → Z) (hf : Continuous (fun z : X × Y => f z.1 z.2))
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => f (x i) (y i)) l (𝓝 (f a b)) :=
  (hf.tendsto (a,b)).comp (hx.prodMk_nhds hy)

private theorem invert {I : Type*} {l : Filter I} {m : I → M6} {a : M6} (ha : a.det ≠ 0)
    (hm : Tendsto m l (𝓝 a)) : Tendsto (fun i => (m i)⁻¹) l (𝓝 a⁻¹) := by
  have inv : ContinuousAt Ring.inverse a.det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ha
  exact (continuousAt_matrix_inv a inv).tendsto.comp hm

private theorem six_at {I : Type*} {l : Filter I} {A : I → Normals} {a : Normals}
    (h : Tendsto A l (𝓝 a)) : Tendsto (fun i => six (A i)) l (𝓝 (six a)) :=
  (six_cont.tendsto a).comp h

private theorem det_at {I : Type*} {l : Filter I} {A : I → Normals} {a : Normals}
    (h : Tendsto A l (𝓝 a)) (hs : (six a).det ≠ 0) :
    ∀ᶠ i in l, (six (A i)).det ≠ 0 :=
  ((six_cont.matrix_det.tendsto a).comp h).eventually (isOpen_ne.mem_nhds hs)

theorem recover_limit {ι : Type*} {l : Filter ι} {A : ι → Normals} {t : ι → Time}
    {A₀ : Normals} {t₀ : Time} (hs : (six A₀).det ≠ 0)
    (ha : Tendsto A l (𝓝 A₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun z => recover (A z) (t z)) l (𝓝 (recover A₀ t₀)) := by
  have R := lift2 rhs rhs_cont ha ht
  have M := invert hs (six_at ha)
  have V := lift2 (fun (x : Space) (B : M6) => x ᵥ* B)
    (continuous_fst.matrix_vecMul continuous_snd) R M
  exact lift2 assemble assemble_cont ht V

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem physical_limit {ι : Type*} {l : Filter ι}
    (κ : ℝ) (F : ι → H → Laboratory) (U Ui : ι → H → M3)
    (q : H) (d : Fin 4 → H) (N : ι → Fin 9 → Tangent)
    (hr : ∀ᶠ ε in l, (actualMaterialNineNormalMatrix κ (F ε) (U ε) (Ui ε) q d (N ε)).det ≠ 0)
    {A₀ : Normals} {t₀ : Time} (hs : (six A₀).det ≠ 0)
    (ha : Tendsto (fun ε => physical κ (F ε) (U ε) (Ui ε) q d (N ε)) l (𝓝 A₀))
    (ht : Tendsto (fun ε => actualSourceMixedTimeCoefficients
      (actualMaterialMissingArray κ (F ε) (U ε) (Ui ε) q d (N ε))) l (𝓝 t₀)) :
    Tendsto (fun ε => actualMaterialMissingArray κ (F ε) (U ε) (Ui ε) q d (N ε))
      l (𝓝 (recover A₀ t₀)) := by
  have he := det_at ha hs
  apply (recover_limit hs ha ht).congr'
  filter_upwards [hr,he] with ε h1 h2
  exact (physical_readback κ (F ε) (U ε) (Ui ε) q d (N ε) h1 h2).symm

def expected (r ℓ c : ℝ) : Mat4 :=
  !![1, 0, 0, c;
     0, 0, r, 0;
     0, r, -2*ℓ*r, 0;
     c, 0, 0, 0]

theorem det_expected (r ℓ c : ℝ) :
    (expected r ℓ c).det = r^2*c^2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,expected,Matrix.det_fin_three,Fin.succAbove]
  ring

#print axioms physical_limit
#print axioms det_expected
end
end SAQG.Sections.Gravity.MaterialGramConnection.Spatial9
