import Foundation.WessZuminoDuffyFaces
import Foundation.WessZuminoAffineFace

/-! Actual rectangular WZ transgression in a Duffy simplex chart:
the four inherited faces carry the alternating simplex signs, and
the two collapsed faces have zero current. The starting homotopy
has a genuine ambient C² SU(3) representative; extending arbitrary
locally smooth chain maps to such representatives is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino
namespace SAQG.Foundation.WessZumino

abbrev WZBarycentricChart := ℝ × Real4

theorem wzDuffy2_contDiff : ContDiff ℝ 2 wzDuffy2 := by
  have h (i : Fin 2) : ContDiff ℝ 2 (fun x : Duffy2 => x i) :=
    (ContinuousLinearMap.proj i : Duffy2 →L[ℝ] ℝ).contDiff
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact h 0
  · exact (contDiff_const.sub (h 0)).mul (h 1)
  · exact (contDiff_const.sub (h 0)).mul (contDiff_const.sub (h 1))

theorem wzDuffy3_contDiff : ContDiff ℝ 2 wzDuffy3 := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun x : Real3 => x i) :=
    (ContinuousLinearMap.proj i : Real3 →L[ℝ] ℝ).contDiff
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact h 0
  · exact (contDiff_const.sub (h 0)).mul (h 1)
  · exact ((contDiff_const.sub (h 0)).mul (contDiff_const.sub (h 1))).mul (h 2)
  · exact ((contDiff_const.sub (h 0)).mul (contDiff_const.sub (h 1))).mul (contDiff_const.sub (h 2))

noncomputable def wzDuffyCube (U : SmoothSU3 WZBarycentricChart) : SmoothSU3 VariationChart :=
  pullbackSmoothSU3 U (fun x => (x.1,wzDuffy3 x.2))
    (contDiff_fst.prodMk (wzDuffy3_contDiff.comp contDiff_snd))

noncomputable def wzDuffySimplexFace (U : SmoothSU3 WZBarycentricChart) (i : Fin 4) :
    SmoothSU3 WZFaceChart :=
  pullbackSmoothSU3 U (fun x => (x.1,Fin.insertNth i 0 (wzDuffy2 x.2)))
    (contDiff_fst.prodMk ((wzInsertZeroCLM i).contDiff.comp
      (wzDuffy2_contDiff.comp contDiff_snd)))

theorem smoothSU3_eq_of_field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : SmoothSU3 E} (h : F.field = G.field) : F = G := by
  cases F
  cases G
  cases h
  rfl

theorem wzDuffyCube_inherited_faces (U : SmoothSU3 WZBarycentricChart) :
    wzFacePullback (wzDuffyCube U) 0 0 = wzDuffySimplexFace U 0 ∧
    wzFacePullback (wzDuffyCube U) 1 0 = wzDuffySimplexFace U 1 ∧
    wzFacePullback (wzDuffyCube U) 2 0 = wzDuffySimplexFace U 2 ∧
    wzFacePullback (wzDuffyCube U) 2 1 = wzDuffySimplexFace U 3 := by
  constructor
  · apply smoothSU3_eq_of_field
    funext p
    change U.field (p.1,wzDuffy3 (Fin.insertNth 0 0 p.2)) = _
    rw [wzDuffy3_lower0]
    rfl
  constructor
  · apply smoothSU3_eq_of_field
    funext p
    change U.field (p.1,wzDuffy3 (Fin.insertNth 1 0 p.2)) = _
    rw [wzDuffy3_lower1]
    rfl
  constructor
  · apply smoothSU3_eq_of_field
    funext p
    change U.field (p.1,wzDuffy3 (Fin.insertNth 2 0 p.2)) = _
    rw [wzDuffy3_lower2]
    rfl
  · apply smoothSU3_eq_of_field
    funext p
    change U.field (p.1,wzDuffy3 (Fin.insertNth 2 1 p.2)) = _
    rw [wzDuffy3_upper2]
    rfl

theorem wzFaceCartanNatural_zero_second
    (U : SmoothSU3 WZFaceChart) (r : ℝ) (z : Duffy2)
    (h : ∀ s : ℝ, U.field (r,z+s • Pi.single 1 (1:ℝ)) = U.field (r,z)) :
    wzFaceCartanNatural U r z = 0 := by
  have hd : HasDerivAt (fun s : ℝ => (r,z+s • Pi.single 1 (1:ℝ))) (wzFaceBasisX 1) 0 := by
    have hlin := ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single 1 (1:ℝ) : Duffy2)).const_add z
    simpa only [wzFaceBasisX,one_smul,id_eq] using (hasDerivAt_const (0:ℝ) r).prodMk hlin
  let γ : ℝ → WZFaceChart := fun s => (r,z+s • Pi.single 1 (1:ℝ))
  have hγ : γ 0 = (r,z) := by simp [γ]
  have H := ((U.smooth.differentiable (by decide) (γ 0)).hasFDerivAt).comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ => U.field (r,z+s • Pi.single 1 (1:ℝ)))
    (dM U.field (γ 0) (wzFaceBasisX 1)) 0 at H
  rw [hγ] at H
  have he : (fun s : ℝ => U.field (r,z+s • Pi.single 1 (1:ℝ))) =
      fun _ : ℝ => U.field (r,z) := funext h
  rw [he] at H
  have h0 := H.unique (hasDerivAt_const (0:ℝ) (U.field (r,z)))
  simp [wzFaceCartanNatural,cartanDensity,current,h0,cartan,comm]

theorem wzDuffyCube_collapsed_face0 (U : SmoothSU3 WZBarycentricChart) (r : ℝ) (z : Duffy2) :
    wzFaceCartanNatural (wzFacePullback (wzDuffyCube U) 0 1) r z = 0 := by
  apply wzFaceCartanNatural_zero_second
  intro s
  change U.field (r,wzDuffy3 (Fin.insertNth 0 1 (z+s • Pi.single 1 1))) =
    U.field (r,wzDuffy3 (Fin.insertNth 0 1 z))
  simp only [wzDuffy3_upper0_collapsed]

theorem wzDuffyCube_collapsed_face1 (U : SmoothSU3 WZBarycentricChart) (r : ℝ) (z : Duffy2) :
    wzFaceCartanNatural (wzFacePullback (wzDuffyCube U) 1 1) r z = 0 := by
  apply wzFaceCartanNatural_zero_second
  intro s
  change U.field (r,wzDuffy3 (Fin.insertNth 1 1 (z+s • Pi.single 1 1))) =
    U.field (r,wzDuffy3 (Fin.insertNth 1 1 z))
  rw [wzDuffy3_upper1_collapsed,wzDuffy3_upper1_collapsed]
  simp

noncomputable def wzDuffyFaceWork (U : SmoothSU3 WZBarycentricChart) (i : Fin 4) (r : ℝ) : ℂ :=
  ∫ z in Icc (0 : Duffy2) 1, wzFaceCartanNatural (wzDuffySimplexFace U i) r z

theorem wzDuffyCube_flux_exact (U : SmoothSU3 WZBarycentricChart) (r : ℝ) :
    boundaryFlux (wzDuffyCube U) r 0 1 =
      -(wzDuffyFaceWork U 0 r - wzDuffyFaceWork U 1 r +
        wzDuffyFaceWork U 2 r - wzDuffyFaceWork U 3 r) := by
  have ⟨h0,h1,h2,h3⟩ := wzDuffyCube_inherited_faces U
  unfold boundaryFlux
  rw [Fin.sum_univ_three]
  have hD (i : Fin 3) : Icc ((0 : Space3) ∘ i.succAbove) ((1 : Space3) ∘ i.succAbove) =
      Icc (0 : Duffy2) 1 := rfl
  simp only [hD]
  simp_rw [wzFaceCurrent_is_oriented_pullback]
  have hS0 : wzFaceOrientation 0 = 1 := by norm_num [wzFaceOrientation]
  have hS1 : wzFaceOrientation 1 = -1 := by norm_num [wzFaceOrientation]
  have hS2 : wzFaceOrientation 2 = 1 := by norm_num [wzFaceOrientation]
  simp [hS0,hS1,hS2,h0,h1,h2,h3,wzDuffyCube_collapsed_face0,
    wzDuffyCube_collapsed_face1,wzDuffyFaceWork,integral_neg]
  ring

theorem wzDuffyWZ_transgression (U : SmoothSU3 WZBarycentricChart) (r : ℝ) :
    HasDerivAt (boxWZ (wzDuffyCube U) 0 1)
      (-3*(wzDuffyFaceWork U 0 r-wzDuffyFaceWork U 1 r+
        wzDuffyFaceWork U 2 r-wzDuffyFaceWork U 3 r)) r := by
  have h := boxWZ_hasDerivAt (wzDuffyCube U) 0 1 (fun _ => zero_le_one) r
  rw [wzDuffyCube_flux_exact] at h
  convert h using 1
  ring

end SAQG.Foundation.WessZumino
