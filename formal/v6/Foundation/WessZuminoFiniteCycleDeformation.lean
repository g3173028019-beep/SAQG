import Foundation.WessZuminoSimplexHomotopy
import Foundation.WessZuminoDuffyChain

/-! A finite smooth simplex cycle with genuinely shared parameterized
face traces admits a common smooth deformation to a single embedded
SU(2) fiber, with its Duffy-parametrized Cartan integral unchanged.
The formal integer multiplicity condition is the zero boundary
condition on the actual face catalogue. Identification with the
usual standard-simplex integral and the integer S³ degree pairing
are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Set
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

theorem wzDuffy3_boxFace_mem (i : Fin 3) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (z : Duffy2) (hz : z ∈ Icc 0 1) :
    Fin.insertNth (α := fun _ : Fin 3 => ℝ) i b z ∈ Icc (0 : Real3) 1 := by
  constructor
  · intro k
    exact Fin.succAboveCases i (by simpa using hb.1) (fun j => by simpa using hz.1 j) k
  · intro k
    exact Fin.succAboveCases i (by simpa using hb.2) (fun j => by simpa using hz.2 j) k

theorem wzDuffySimplexFace_mem (i : Fin 4) (z : Duffy2) (hz : z ∈ Icc 0 1) :
    Fin.insertNth (α := fun _ : Fin 4 => ℝ) i 0 (wzDuffy2 z) ∈ su3Simplex3Weights := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  fin_cases i
  · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) (0 : Fin 4) 0 (wzDuffy2 z) ∈ su3Simplex3Weights
    rw [← wzDuffy3_lower0]
    exact wzDuffy3_maps_simplex _ (wzDuffy3_boxFace_mem 0 0 h0 z hz)
  · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) (1 : Fin 4) 0 (wzDuffy2 z) ∈ su3Simplex3Weights
    rw [← wzDuffy3_lower1]
    exact wzDuffy3_maps_simplex _ (wzDuffy3_boxFace_mem 1 0 h0 z hz)
  · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) (2 : Fin 4) 0 (wzDuffy2 z) ∈ su3Simplex3Weights
    rw [← wzDuffy3_lower2]
    exact wzDuffy3_maps_simplex _ (wzDuffy3_boxFace_mem 2 0 h0 z hz)
  · change Fin.insertNth (α := fun _ : Fin 4 => ℝ) (3 : Fin 4) 0 (wzDuffy2 z) ∈ su3Simplex3Weights
    rw [← wzDuffy3_upper2]
    exact wzDuffy3_maps_simplex _ (wzDuffy3_boxFace_mem 2 1 h1 z hz)

noncomputable def wzIdentityFace : SmoothSU3 WZFaceChart :=
  ⟨fun _ => 1,contDiff_const,fun _ => one_mem _⟩

theorem wzLocalFiniteSmoothCycle_deforms_without_changing_integral
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (F : ι → LocalWZSimplex3) (c : ι → ℤ) (f : ι × Fin 4 → κ)
    (hTrace : ∀ a b : ι × Fin 4, f a = f b → ∀ z ∈ Icc (0 : Duffy2) 1,
      (F a.1).field (Fin.insertNth a.2 0 (wzDuffy2 z)) =
        (F b.1).field (Fin.insertNth b.2 0 (wzDuffy2 z)))
    (hCycle : ∀ k, (∑ a : ι × Fin 4,
      if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    ∃ P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ,
      ∃ U : ι → SmoothSU3 WZBarycentricChart,
        (∀ i x, x ∈ su3Simplex3Weights →
          (U i).field (0,x) = (F i).field x ∧
          ∃ z w : ℂ, ‖z‖^2+‖w‖^2 = 1 ∧
            (U i).field (1,x) = (P * su3PoleSection (-su3North)) * embeddedSU2Block z w) ∧
        wzDuffyChainIntegral c U 0 = wzDuffyChainIntegral c U 1 := by
  classical
  obtain ⟨P,hP,U,hPole,hRep⟩ := wzLocalSimplexFamily_common_global_representatives F
  let V (k : κ) : SmoothSU3 WZFaceChart :=
    if h : ∃ a, f a = k then wzDuffySimplexFace (U h.choose.1) h.choose.2 else wzIdentityFace
  have hFace i j : EqOn (wzDuffySimplexFace (U i) j).field (V (f (i,j))).field wzFacePrism := by
    intro p hp
    let z := p.2
    have hz : z ∈ Icc (0 : Duffy2) 1 := hp.2
    let k := f (i,j)
    have hOwn : ∃ a, f a = k := ⟨(i,j),rfl⟩
    let a := hOwn.choose
    have hfa : f a = k := hOwn.choose_spec
    have hV : V k = wzDuffySimplexFace (U a.1) a.2 := dite_eq_left hOwn
    change (wzDuffySimplexFace (U i) j).field p = (V k).field p
    rw [hV]
    change (U i).field (p.1,Fin.insertNth j 0 (wzDuffy2 z)) =
      (U a.1).field (p.1,Fin.insertNth a.2 0 (wzDuffy2 z))
    rw [hRep i (show (p.1,Fin.insertNth j 0 (wzDuffy2 z)) ∈
        (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,wzDuffySimplexFace_mem j z hz⟩),
      hRep a.1 (show (p.1,Fin.insertNth a.2 0 (wzDuffy2 z)) ∈
        (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,wzDuffySimplexFace_mem a.2 z hz⟩)]
    exact congrArg (su3TranslatedPoleDeform P p.1) (hTrace (i,j) a hfa.symm z hz)
  refine ⟨P,hP,U,?_,wzDuffyChain_integral_constant c U f V hFace hCycle 0 1⟩
  intro i x hx
  obtain ⟨_,hStart,hEnd⟩ := su3TranslatedPoleDeform_retract P ((F i).field x) hP
    ((F i).specialUnitary x ((F i).containsSimplex hx)) (hPole i x hx)
  constructor
  · rw [hRep i (show (0,x) ∈ (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,hx⟩)]
    exact hStart
  · obtain ⟨z,w,hzw,he⟩ := hEnd
    refine ⟨z,w,hzw,?_⟩
    rw [hRep i (show (1,x) ∈ (univ : Set ℝ) ×ˢ su3Simplex3Weights from ⟨mem_univ _,hx⟩)]
    exact he

end SAQG.Foundation.WessZumino
