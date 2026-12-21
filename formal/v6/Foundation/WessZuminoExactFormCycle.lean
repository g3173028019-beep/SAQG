import Foundation.WessZuminoExactFormBox
import Foundation.WessZuminoDuffyChain

/-! Exact-form cancellation on a genuinely closed finite smooth
simplex cycle. The ambient 2-form is arbitrary, including the
compact chart primitive needed for the SU(2) period. Actual shared
parameterized face tangents, the inherited orientations, and the
collapsed faces are built from the prior Duffy definitions. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
open Set MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator SAQG.Foundation.WessZumino Topology
namespace SAQG.Foundation.WessZumino

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def wzExactNaturalFaceDensity (form : WZTwoFormOn F) (f : Duffy2 → F) (z : Duffy2) : ℝ :=
  form (f z) (fun i => fderiv ℝ f z (Pi.single i 1))

noncomputable def wzExactNaturalFaceIntegral (form : WZTwoFormOn F) (f : Duffy2 → F) : ℝ :=
  ∫ z in Icc (0 : Duffy2) 1, wzExactNaturalFaceDensity form f z

def wzGenericDuffyFace (f : Real4 → F) (i : Fin 4) (z : Duffy2) : F :=
  f (Fin.insertNth i 0 (wzDuffy2 z))

def wzGenericBoxFace (f : Space3 → F) (i : Fin 3) (b : ℝ) (z : Duffy2) : F :=
  f (Fin.insertNth i b z)

theorem wzGenericDuffyFace_contDiff (f : Real4 → F) (hf : ContDiff ℝ 2 f) (i : Fin 4) :
    ContDiff ℝ 2 (wzGenericDuffyFace f i) :=
  hf.comp ((wzInsertZeroCLM i).contDiff.comp wzDuffy2_contDiff)

theorem wzGenericBoxFace_contDiff (f : Space3 → F) (hf : ContDiff ℝ 2 f) (i : Fin 3) (b : ℝ) :
    ContDiff ℝ 2 (wzGenericBoxFace f i b) := by
  have he : (fun z : Duffy2 => Fin.insertNth i b z) =
      fun z => wzInsertZeroCLM i z + Pi.single i b := funext (wzInsertNth_affine i b)
  unfold wzGenericBoxFace
  simp only [he]
  exact hf.comp ((wzInsertZeroCLM i).contDiff.add contDiff_const)

theorem wzExactFace_is_oriented_pullback (form : WZTwoFormOn F) (f : Space3 → F)
    (hf : ContDiff ℝ 2 f) (i : Fin 3) (b : ℝ) (z : Duffy2) :
    wzTwoFormFaceComponent (wzPullbackTwoForm form f) i (Fin.insertNth i b z) =
      (-1:ℝ)^i.val • wzExactNaturalFaceDensity form (wzGenericBoxFace f i b) z := by
  let e (y : Duffy2) : Space3 := Fin.insertNth i b y
  have hE : HasFDerivAt e (wzInsertZeroCLM i) z := by
    have he : e = fun y => wzInsertZeroCLM i y + Pi.single i b := funext (wzInsertNth_affine i b)
    rw [he]
    exact (wzInsertZeroCLM i).hasFDerivAt.add_const _
  let L := fderiv ℝ f (e z)
  have hF : HasFDerivAt f L (e z) := (hf.differentiable (by decide) (e z)).hasFDerivAt
  have he : fderiv ℝ (wzGenericBoxFace f i b) z = L.comp (wzInsertZeroCLM i) :=
    (hF.comp z hE).fderiv
  change (-1:ℝ)^i.val • form (f (e z)) (fun j => L (spaceBasis (i.succAbove j))) =
    (-1:ℝ)^i.val • form (f (e z)) (fun j => fderiv ℝ (wzGenericBoxFace f i b) z (Pi.single j 1))
  rw [he]
  congr 2
  funext j
  change L (spaceBasis (i.succAbove j)) = L (wzInsertZeroCLM i (Pi.single j 1))
  rw [wzInsertZeroCLM_single]
  rfl

theorem wzExactNaturalFaceDensity_zero_second (form : WZTwoFormOn F)
    (f : Duffy2 → F) (hf : Differentiable ℝ f) (z : Duffy2)
    (h : ∀ s : ℝ, f (z+s • Pi.single 1 (1:ℝ)) = f z) :
    wzExactNaturalFaceDensity form f z = 0 := by
  have hd : HasDerivAt (fun s : ℝ => z+s • Pi.single 1 (1:ℝ)) (Pi.single 1 (1:ℝ) : Duffy2) 0 := by
    simpa only [id_eq,one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single 1 (1:ℝ) : Duffy2)).const_add z
  let γ : ℝ → Duffy2 := fun s => z+s • Pi.single 1 (1:ℝ)
  have hγ : γ 0 = z := by simp [γ]
  have hH := (hf (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [hγ] at hH
  have hEq : (fun s : ℝ => f (γ s)) = fun _ : ℝ => f z := funext h
  have hH' : HasDerivAt (fun _ : ℝ => f z) (fderiv ℝ f z (Pi.single 1 1)) 0 := hEq ▸ hH
  exact (form (f z)).map_coord_zero (i := 1) (hH'.unique (hasDerivAt_const 0 (f z)))

theorem wzExactNaturalFaceIntegral_eq_trace (form : WZTwoFormOn F) (f g : Duffy2 → F)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : EqOn f g (Icc (0:Duffy2) 1)) :
    wzExactNaturalFaceIntegral form f = wzExactNaturalFaceIntegral form g := by
  have hu : UniqueDiffOn ℝ (Icc (0 : Duffy2) 1) := by
    rw [← pi_univ_Icc]
    exact UniqueDiffOn.univ_pi (fun i => uniqueDiffOn_Icc (show (0 : Duffy2) i < (1 : Duffy2) i
      from zero_lt_one))
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  have hf' := (hf z).hasFDerivAt.hasFDerivWithinAt (s := Icc (0:Duffy2) 1)
  have hg' := (hg z).hasFDerivAt.hasFDerivWithinAt (s := Icc (0:Duffy2) 1)
  have he := (hu z hz).eq (hf'.congr' h.symm hz) hg'
  simp only [wzExactNaturalFaceDensity,h hz,he]

theorem wzDuffyExactForm_stokes (form : WZTwoFormOn F) (hform : ContDiff ℝ 1 form)
    (f : Real4 → F) (hf : ContDiff ℝ 2 f) :
    (∫ x in Icc (0:Space3) 1, extDeriv form (f (wzDuffy3 x))
      (fun i => fderiv ℝ (f ∘ wzDuffy3) x (spaceBasis i))) =
      - ∑ i : Fin 4, (wzSimplexFaceSign i : ℝ) * wzExactNaturalFaceIntegral form (wzGenericDuffyFace f i) := by
  let g := f ∘ wzDuffy3
  have hg : ContDiff ℝ 2 g := hf.comp wzDuffy3_contDiff
  change (∫ x in Icc (0:Space3) 1, extDeriv form (g x)
    (fun i => fderiv ℝ g x (spaceBasis i))) = _
  rw [wzExactForm_box_pullback_stokes form hform g hg (0:Space3) 1 (fun _ => zero_le_one)]
  have e0 : wzGenericBoxFace g 0 0 = wzGenericDuffyFace f 0 :=
    funext (fun z => (wzDuffy3_face_pullback f z).1)
  have e1 : wzGenericBoxFace g 1 0 = wzGenericDuffyFace f 1 :=
    funext (fun z => (wzDuffy3_face_pullback f z).2.1)
  have e2 : wzGenericBoxFace g 2 0 = wzGenericDuffyFace f 2 :=
    funext (fun z => (wzDuffy3_face_pullback f z).2.2.1)
  have e3 : wzGenericBoxFace g 2 1 = wzGenericDuffyFace f 3 :=
    funext (fun z => (wzDuffy3_face_pullback f z).2.2.2)
  have ez0 (z : Duffy2) : wzExactNaturalFaceDensity form (wzGenericBoxFace g 0 1) z = 0 := by
    apply wzExactNaturalFaceDensity_zero_second form _ ((wzGenericBoxFace_contDiff g hg 0 1).differentiable (by decide))
    intro s
    change f (wzDuffy3 (Fin.insertNth 0 1 (z+s • Pi.single 1 1))) = f (wzDuffy3 (Fin.insertNth 0 1 z))
    simp only [wzDuffy3_upper0_collapsed]
  have ez1 (z : Duffy2) : wzExactNaturalFaceDensity form (wzGenericBoxFace g 1 1) z = 0 := by
    apply wzExactNaturalFaceDensity_zero_second form _ ((wzGenericBoxFace_contDiff g hg 1 1).differentiable (by decide))
    intro s
    change f (wzDuffy3 (Fin.insertNth 1 1 (z+s • Pi.single 1 1))) = f (wzDuffy3 (Fin.insertNth 1 1 z))
    rw [wzDuffy3_upper1_collapsed,wzDuffy3_upper1_collapsed]
    simp
  unfold wzExactFormBoundaryFlux
  rw [Fin.sum_univ_three,Fin.sum_univ_four]
  have hD (i : Fin 3) : Icc ((0 : Space3) ∘ i.succAbove) ((1 : Space3) ∘ i.succAbove) =
      Icc (0 : Duffy2) 1 := rfl
  simp only [hD]
  simp_rw [wzExactFace_is_oriented_pullback form g hg]
  norm_num [e0,e1,e2,e3,ez0,ez1,wzSimplexFaceSign,wzExactNaturalFaceIntegral,integral_neg]
  ring

theorem wzRealWeightedFaces_cancel {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℤ) (f : ι → κ) (A : κ → ℝ)
    (hc : ∀ k, (∑ i, if f i = k then d i else 0) = 0) :
    (∑ i, (d i : ℝ)*A (f i)) = 0 := by
  have h := wzWeightedFaces_cancel d f (fun k => (A k : ℂ)) hc
  exact_mod_cast h

theorem wzDuffyExactForm_closed_chain {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (form : WZTwoFormOn F) (hform : ContDiff ℝ 1 form)
    (Fmap : ι → Real4 → F) (hF : ∀ i, ContDiff ℝ 2 (Fmap i))
    (f : ι × Fin 4 → κ) (V : κ → Duffy2 → F) (hV : ∀ k, Differentiable ℝ (V k))
    (c : ι → ℤ)
    (hTrace : ∀ i j, EqOn (wzGenericDuffyFace (Fmap i) j) (V (f (i,j))) (Icc (0:Duffy2) 1))
    (hCycle : ∀ k, (∑ a : ι × Fin 4, if f a = k then c a.1*wzSimplexFaceSign a.2 else 0) = 0) :
    (∑ i,(c i : ℝ)*∫ x in Icc (0:Space3) 1, extDeriv form (Fmap i (wzDuffy3 x))
      (fun j => fderiv ℝ (Fmap i ∘ wzDuffy3) x (spaceBasis j))) = 0 := by
  let A (k : κ) := wzExactNaturalFaceIntegral form (V k)
  have hA (i : ι) (j : Fin 4) : wzExactNaturalFaceIntegral form (wzGenericDuffyFace (Fmap i) j) =
      A (f (i,j)) := wzExactNaturalFaceIntegral_eq_trace form _ _
        ((wzGenericDuffyFace_contDiff _ (hF i) j).differentiable (by decide)) (hV _) (hTrace i j)
  have h := wzRealWeightedFaces_cancel (fun a : ι × Fin 4 => c a.1*wzSimplexFaceSign a.2) f A hCycle
  rw [Fintype.sum_prod_type] at h
  simp_rw [wzDuffyExactForm_stokes form hform _ (hF _),hA]
  calc
    _ = - ∑ i, ∑ j : Fin 4, ((c i*wzSimplexFaceSign j : ℤ) : ℝ)*A (f (i,j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_neg,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Int.cast_mul]
      ring
    _ = 0 := by rw [h,neg_zero]

end SAQG.Foundation.WessZumino
