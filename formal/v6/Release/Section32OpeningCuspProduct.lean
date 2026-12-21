import Release.Section32PhysicalPVCoreHolder
import Release.Section32AbelWeightedCompact

/-! The literal edge profile is a C² normalized Abel amplitude times
h sqrt(h), and zero on the negative side. On each compact subslab its
derivative is half-Hölder with a real finite constant. -/
namespace SAQG.Release.Section32
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_opening_cusp_product_modulus (A : ℝ→ℝ) (r : ℝ) (R : 0<r)
    (AC : ContDiffOn ℝ 2 A (Ioo (-(2*r)) (2*r))) :
    let f := fun h=>openingCusp h*A h
    (∀ x∈Icc (-r) r,HasDerivAt f (deriv f x) x) ∧
      ContinuousOn (deriv f) (Icc (-r) r) ∧
      ∃ k≥0,∀ x∈Icc (-r) r,∀ y∈Icc (-r) r,
        |deriv f x-deriv f y|≤k*Real.sqrt |x-y| := by
  intro f
  let J := Icc (-r) r
  let J' := Ioo (-(2*r)) (2*r)
  let p := fun h : ℝ=>(3/2:ℝ)*Real.sqrt h
  let q := openingCusp
  have sub : J⊆J' := by
    intro z Z
    change -r≤z ∧ z≤r at Z
    exact ⟨by linarith [Z.1],by linarith [Z.2]⟩
  have C₁ : ContDiffOn ℝ 1 A J := (AC.mono sub).of_le (by norm_num)
  have C₂e : ContDiffOn ℝ 1 (deriv A) J' := AC.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have C₂ := C₂e.mono sub
  have QC : Continuous q := continuous_iff_continuousAt.2 fun x=>(opening_cusp_hasDerivAt x).continuousAt
  have PC : Continuous p := Real.continuous_sqrt.const_mul _
  have der (x : ℝ) (X : x∈J) :
      HasDerivAt f (p x*A x+q x*deriv A x) x := by
    have DA := (AC _ (sub X)).contDiffAt (isOpen_Ioo.mem_nhds (sub X))
    exact (opening_cusp_hasDerivAt x).mul (DA.differentiableAt (by norm_num)).hasDerivAt
  have read (x : ℝ) (X : x∈J) : deriv f x=p x*A x+q x*deriv A x := (der x X).deriv
  refine ⟨fun x X=>by rw [read x X]; exact der x X,
    ((PC.continuousOn.mul C₁.continuousOn).add (QC.continuousOn.mul C₂.continuousOn)).congr
      (fun x X=>read x X),?_⟩
  obtain ⟨L,Lh⟩ := C₁.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨M,Mh⟩ := C₂.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  let F : ℝ→ℝ := fun x=>|p x|+|q x|+|A x|+|deriv A x|
  have FC : ContinuousOn F J :=
    ((PC.continuousOn.abs.add QC.continuousOn.abs).add C₁.continuousOn.abs).add C₂.continuousOn.abs
  obtain ⟨m,mJ,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -r≤r)) FC
  let N : ℝ := F m
  have N0 : 0≤N := by dsimp [N,F]; positivity
  have NB (x : ℝ) (X : x∈J) : |p x|≤N ∧ |q x|≤N ∧ |A x|≤N ∧ |deriv A x|≤N := by
    have h : F x≤N := hMax X
    unfold F at h
    exact ⟨by linarith [abs_nonneg (q x),abs_nonneg (A x),abs_nonneg (deriv A x)],
      by linarith [abs_nonneg (p x),abs_nonneg (A x),abs_nonneg (deriv A x)],
      by linarith [abs_nonneg (p x),abs_nonneg (q x),abs_nonneg (deriv A x)],
      by linarith [abs_nonneg (p x),abs_nonneg (q x),abs_nonneg (A x)]⟩
  let Nn : ℝ≥0 := ⟨N,N0⟩
  have QL : LipschitzOnWith Nn q J :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _=>(opening_cusp_hasDerivAt x).hasDerivWithinAt)
      (fun x X=>by exact_mod_cast (show ‖p x‖≤N from by simpa [Real.norm_eq_abs] using (NB x X).1))
  let T := Real.sqrt (2*r)
  let k := (3/2:ℝ)*N+(L:ℝ)*N*T+N^2*T+(M:ℝ)*N*T
  have T0 : 0≤T := Real.sqrt_nonneg _
  refine ⟨k,by unfold k; positivity,fun x X y Y=>?_⟩
  have A₁ := Lh.dist_le_mul x X y Y
  have A₂ := Mh.dist_le_mul x X y Y
  have A₃ := QL.dist_le_mul x X y Y
  simp only [Real.dist_eq] at A₁ A₂ A₃
  change |q x-q y|≤N*|x-y| at A₃
  have A₄ : |p x-p y|≤(3/2:ℝ)*Real.sqrt |x-y| := by
    unfold p
    rw [← mul_sub,abs_mul,abs_of_nonneg (show 0≤(3/2:ℝ) by norm_num)]
    exact mul_le_mul_of_nonneg_left (sqrt_half_holder_bound x y) (by norm_num)
  have XT : |x-y|≤2*r := by
    change -r≤x ∧ x≤r at X
    change -r≤y ∧ y≤r at Y
    exact abs_le.2 ⟨by linarith [X.1,Y.2],by linarith [X.2,Y.1]⟩
  have mod : |x-y|≤T*Real.sqrt |x-y| := by
    have S := Real.sqrt_le_sqrt XT
    have P := mul_le_mul_of_nonneg_right S (Real.sqrt_nonneg |x-y|)
    simpa [T,← pow_two,Real.sq_sqrt (abs_nonneg (x-y))] using P
  rw [read x X,read y Y]
  have algebra : p x*A x+q x*deriv A x-(p y*A y+q y*deriv A y)=
    ((p x-p y)*A x+p y*(A x-A y))+
      ((q x-q y)*deriv A x+q y*(deriv A x-deriv A y)) := by ring
  rw [algebra]
  calc
    _ ≤ (|(p x-p y)*A x|+|p y*(A x-A y)|)+
      (|(q x-q y)*deriv A x|+|q y*(deriv A x-deriv A y)|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
    _ ≤ (((3/2:ℝ)*Real.sqrt |x-y|)*N+N*((L:ℝ)*|x-y|))+
      ((N*|x-y|)*N+N*((M:ℝ)*|x-y|)) := by
        simp only [abs_mul]
        exact add_le_add
          (add_le_add (mul_le_mul A₄ (NB x X).2.2.1 (abs_nonneg _) (by positivity))
            (mul_le_mul (NB y Y).1 A₁ (abs_nonneg _) N0))
          (add_le_add (mul_le_mul A₃ (NB x X).2.2.2 (abs_nonneg _) (by positivity))
            (mul_le_mul (NB y Y).2.1 A₂ (abs_nonneg _) N0))
    _ ≤ (((3/2:ℝ)*Real.sqrt |x-y|)*N+N*((L:ℝ)*(T*Real.sqrt |x-y|)))+
      ((N*(T*Real.sqrt |x-y|))*N+N*((M:ℝ)*(T*Real.sqrt |x-y|))) := by gcongr
    _ = _ := by unfold k; ring

#print axioms actual_opening_cusp_product_modulus
end
end SAQG.Release.Section32
