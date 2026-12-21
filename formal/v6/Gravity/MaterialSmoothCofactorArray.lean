import Gravity.MaterialActualScalarLift

/-! Smooth local cofactor regularity for the actual §9 right inverse.
This removes its apparent differentiability premise for the generated
scalar cofactor when the underlying geometry is smoothly regular. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Matrix Set Filter
open scoped Topology BigOperators ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def MaterialSmoothRows {m n : Type*} (A : H→Matrix m n ℝ) (q : H) : Prop :=
  ∀ i j,ContDiffAt ℝ ∞ (fun x=>A x i j) q

private theorem smooth_scalar_prod {ι : Type*} [DecidableEq ι] (f : ι→H→ℝ)
    (q : H) (s : Finset ι) (h : ∀ i∈s,ContDiffAt ℝ ∞ (f i) q) :
    ContDiffAt ℝ ∞ (fun x=>∏ i∈s,f i x) q := by
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : H=>(1:ℝ)) q)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))

theorem MaterialSmoothRows.det {n : Type*} [Fintype n] [DecidableEq n]
    {A : H→Matrix n n ℝ} {q : H} (h : MaterialSmoothRows A q) :
    ContDiffAt ℝ ∞ (fun x=>(A x).det) q := by
  simp only [Matrix.det_apply']
  refine ContDiffAt.sum (s:=Finset.univ) (fun σ _=>?_ )
  exact contDiffAt_const.mul (smooth_scalar_prod (fun i x=>A x (σ i) i) q _ (fun i _=>h (σ i) i))

theorem MaterialSmoothRows.adjugate {n : Type*} [Fintype n] [DecidableEq n]
    {A : H→Matrix n n ℝ} {q : H} (h : MaterialSmoothRows A q) :
    MaterialSmoothRows (fun x=>(A x).adjugate) q := by
  intro i j
  simp only [Matrix.adjugate_apply]
  let r : n→ℝ := Pi.single i 1
  have V : MaterialSmoothRows (fun x=>(A x).updateRow j r) q := by
    intro a b
    by_cases e : a=j
    · subst a
      change ContDiffAt ℝ ∞ (fun x=>((A x).updateRow j r) j b) q
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simpa only [Matrix.updateRow_ne e] using h a b
  exact V.det

theorem MaterialSmoothRows.inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : H→Matrix n n ℝ} {q : H} (h : MaterialSmoothRows A q) (hA : (A q).det≠0) :
    MaterialSmoothRows (fun x=>(A x)⁻¹) q := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (h.det.inv hA).mul (h.adjugate i j)

theorem MaterialSmoothRows.mulVec {n m : Type*} [Fintype n]
    {A : H→Matrix m n ℝ} {X : H→n→ℝ} {q : H}
    (h : MaterialSmoothRows A q) (hX : ∀ j,ContDiffAt ℝ ∞ (fun x=>X x j) q) (i : m) :
    ContDiffAt ℝ ∞ (fun x=>(A x *ᵥ X x) i) q := by
  unfold Matrix.mulVec dotProduct
  exact ContDiffAt.sum (s:=Finset.univ) (fun j _=>(h i j).mul (hX j))

theorem original_material_smooth_scalar_partial {f : H→ℝ} {q : H}
    (h : ContDiffAt ℝ ∞ f q) (d : H) :
    ContDiffAt ℝ ∞ (scalarPartial f d) q := by
  let ev : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) d
  exact ev.contDiff.contDiffAt.comp q (h.fderiv_right (by simp))

theorem original_actual_smooth_material_density_Omega
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (q : H)
    (hC : MaterialSmoothRows C q) (hn : (C q).det≠0)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q) :
    ∀ i,ContDiffAt ℝ ∞ (fun x=>actualMaterialDensityOmega d C Γ x i) q := by
  have H (k : Fin 4) :
      ContDiffAt ℝ ∞ (fun x=>actualMaterialArrayDivergence d C Γ x k) q := by
    unfold actualMaterialArrayDivergence
    apply ContDiffAt.add
    · exact ContDiffAt.sum (s:=Finset.univ)
        (fun i _=>original_material_smooth_scalar_partial (hC i k) (d i))
    · apply ContDiffAt.sum (s:=Finset.univ)
      intro i _
      exact ContDiffAt.sum (s:=Finset.univ) (fun j _=>(hΓ k i j).mul (hC i j))
  intro i
  exact ((hC.inv hn).mulVec H i).neg

private theorem smooth_material_current_at
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (f : H→ℝ) (q : H)
    (hΩ : ∀ i,ContDiffAt ℝ ∞ (fun x=>actualMaterialDensityOmega d C Γ x i) q)
    (hF : ContDiffAt ℝ ∞ f q)
    (hCurl : materialCurlSquare (d 0) (fun i=>d i.succ)
      (fun x=>actualMaterialDensityOmega d C Γ x 0)
      (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun x=>actualMaterialCurlCurrent d C Γ f x i) q := by
  let t := d 0
  let dis := fun k : Fin 3=>d k.succ
  let wt := fun x=>actualMaterialDensityOmega d C Γ x 0
  let wi := fun (k : Fin 3) x=>actualMaterialDensityOmega d C Γ x k.succ
  have Cc (k : Fin 3) : ContDiffAt ℝ ∞ (materialActualCurl t (dis k) wt (wi k)) q :=
    (original_material_smooth_scalar_partial (hΩ k.succ) t).sub
      (original_material_smooth_scalar_partial (hΩ 0) (dis k))
  have S : ContDiffAt ℝ ∞ (materialCurlSquare t dis wt wi) q :=
    ContDiffAt.sum (s:=Finset.univ) (fun k _=>(Cc k).pow 2)
  let L := materialCurlPotential t dis wt wi f
  have J (k : Fin 3) : ContDiffAt ℝ ∞ (L k) q :=
    (hF.mul (Cc k)).div S hCurl
  have W (k : Fin 3) (v : H) {w : H→ℝ} (hw : ContDiffAt ℝ ∞ w q) :
      ContDiffAt ℝ ∞ (materialDensityDerivative v w (L k)) q :=
    (original_material_smooth_scalar_partial (J k) v).add (hw.mul (J k))
  cases i using Fin.cases with
  | zero =>
    exact ContDiffAt.sum (s:=Finset.univ) (fun k _=>W k (dis k) (hΩ k.succ))
  | succ k => exact (W k t (hΩ 0)).neg

theorem original_actual_smooth_material_scalar_lift
    (d : Fin 4→H) (C : H→MaterialSmallMatrix) (Γ : MaterialSymbols H) (f : H→ℝ) (q : H)
    (hC : MaterialSmoothRows C q) (hn : (C q).det≠0)
    (hΓ : ∀ i j k,ContDiffAt ℝ ∞ (fun x=>Γ x i j k) q)
    (hF : ContDiffAt ℝ ∞ f q)
    (hCurl : materialCurlSquare (d 0) (fun i=>d i.succ)
      (fun x=>actualMaterialDensityOmega d C Γ x 0)
      (fun i x=>actualMaterialDensityOmega d C Γ x i.succ) q≠0) :
    ∀ i,ContDiffAt ℝ ∞ (fun x=>actualMaterialScalarLift d C Γ f x i) q :=
  (hC.inv hn).mulVec (smooth_material_current_at d C Γ f q
    (original_actual_smooth_material_density_Omega d C Γ q hC hn hΓ) hF hCurl)

#print axioms MaterialSmoothRows.inv
#print axioms original_actual_smooth_material_density_Omega
#print axioms original_actual_smooth_material_scalar_lift
end SAQG.Sections.Gravity.MaterialGramConnection
