import Quantum.Section07CopyLift
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! §7 actual product trial state and genuine connected variance.
The copies' zero-mean lever excitations are orthogonal in the same
finite tensor Hilbert space, so the variance adds as M σ². -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators InnerProductSpace
open WithLp
namespace SAQG.Quantum.Section07

variable {N ι : Type*} [Fintype N] [Fintype ι] [DecidableEq N]

def copiedObservable (j : N) (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι) :
    CopyWave N ι→ₗ[ℂ]CopyWave N ι :=
  conjugateGuideOperator (readCopy j) (componentLift (ComplementLabels (ι:=ι) j) A)

def genuineProductWave (f : N→EuclideanSpace ℂ ι) : CopyWave N ι :=
  toLp 2 (fun w : N→ι => ∏ j, f j (w j))

theorem original_product_wave_inner (f g : N→EuclideanSpace ℂ ι) :
    ⟪genuineProductWave f,genuineProductWave g⟫_ℂ=∏ j,⟪f j,g j⟫_ℂ := by
  simp only [PiLp.inner_apply,genuineProductWave,RCLike.inner_apply]
  simp only [map_prod,←Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ,Finset.mem_univ,Finset.sum_const_zero] using
    (Finset.prod_univ_sum (fun _ : N=>(Finset.univ : Finset ι))
      (fun j i=>g j i*(starRingEnd ℂ) (f j i))).symm

theorem original_product_ground_unit (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1) :
    ‖genuineProductWave (fun _ : N=>Ω)‖=1 := by
  let Ψ := genuineProductWave (fun _ : N=>Ω)
  have hI : ⟪Ψ,Ψ⟫_ℂ=1 := by
    change ⟪genuineProductWave _,genuineProductWave _⟫_ℂ=1
    rw [original_product_wave_inner]
    simp [hΩ]
  have hs : ‖Ψ‖^2=1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ)] at hI
    apply Complex.ofReal_injective
    push_cast
    exact hI
  exact (sq_eq_one_iff.mp hs).resolve_right (fun he=>by
    have h := norm_nonneg Ψ
    linarith only [he,h])

theorem actual_readCopy_coordinate (j : N) (f : CopyWave N ι)
    (r : ComplementLabels (ι:=ι) j) (i : ι) :
    readCopy j f r i=f ((Equiv.funSplitAt j ι).symm (i,r)) := by
  rfl

theorem actual_product_wave_readCopy (j : N) (f : N→EuclideanSpace ℂ ι)
    (r : ComplementLabels (ι:=ι) j) :
    readCopy j (genuineProductWave f) r=(∏ k : {k : N // k≠j}, f k (r k)) • f j := by
  classical
  let e := Equiv.funSplitAt j ι
  ext i
  rw [actual_readCopy_coordinate]
  change (∏ k, f k ((e.symm (i,r)) k))=
    (∏ k : {k : N // k≠j}, f k (r k))*f j i
  have h1 : e.symm (i,r) j=i := congrArg Prod.fst (e.apply_symm_apply (i,r))
  have h2 (k : {k : N // k≠j}) : e.symm (i,r) k = r k :=
    congrFun (congrArg Prod.snd (e.apply_symm_apply (i,r))) k
  rw [←Finset.prod_erase_mul Finset.univ (fun k=>f k ((e.symm (i,r)) k)) (Finset.mem_univ j),h1]
  congr 1
  rw [Finset.prod_subtype (p:=fun k : N=>k≠j) _ (by simp)]
  exact Finset.prod_congr rfl (fun k _=>congrArg (fun y=>f k y) (h2 k))

theorem original_copied_operator_on_actual_product (j : N)
    (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι) (f : N→EuclideanSpace ℂ ι) :
    copiedObservable j A (genuineProductWave f)=
      genuineProductWave (Function.update f j (A (f j))) := by
  classical
  apply (readCopy j).injective
  unfold copiedObservable
  rw [conjugateGuideOperator_apply]
  ext1 r
  rw [componentLift_apply,actual_product_wave_readCopy,actual_product_wave_readCopy,
    Function.update_self,map_smul]
  congr 1
  exact Finset.prod_congr rfl (fun k _=>by rw [Function.update_of_ne k.property])

theorem original_copied_excitation_product_orthogonal
    (Ω : EuclideanSpace ℂ ι) (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι)
    (hcenter : ⟪Ω,A Ω⟫_ℂ=0) (j k : N) (hjk : j≠k) :
    let Ψ := genuineProductWave (fun _ : N=>Ω)
    ⟪copiedObservable j A Ψ,copiedObservable k A Ψ⟫_ℂ=0 := by
  dsimp only
  rw [original_copied_operator_on_actual_product,original_copied_operator_on_actual_product,
    original_product_wave_inner]
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  rw [Function.update_of_ne hjk.symm,Function.update_self]
  exact hcenter

theorem original_copied_excitation_product_norm_sq
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1)
    (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι) (j : N) :
    ‖copiedObservable j A (genuineProductWave (fun _ : N=>Ω))‖^2=‖A Ω‖^2 := by
  let Ψ := genuineProductWave (fun _ : N=>Ω)
  have hC : ⟪copiedObservable j A Ψ,copiedObservable j A Ψ⟫_ℂ=⟪A Ω,A Ω⟫_ℂ := by
    dsimp only [Ψ]
    rw [original_copied_operator_on_actual_product,original_product_wave_inner]
    rw [Finset.prod_eq_single j]
    · rw [Function.update_self]
    · intro k _ hkj
      rw [Function.update_of_ne hkj]
      simp [hΩ]
    · intro h
      exact False.elim (h (Finset.mem_univ j))
  rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ),inner_self_eq_norm_sq_to_K (𝕜:=ℂ)] at hC
  apply Complex.ofReal_injective
  push_cast
  exact hC

theorem original_product_centered_lever_variance
    (Ω : EuclideanSpace ℂ ι) (hΩ : ‖Ω‖=1)
    (A : EuclideanSpace ℂ ι→ₗ[ℂ]EuclideanSpace ℂ ι) (hcenter : ⟪Ω,A Ω⟫_ℂ=0) :
    let Ψ := genuineProductWave (fun _ : N=>Ω)
    ‖∑ j : N,copiedObservable j A Ψ‖^2=(Fintype.card N : ℝ)*‖A Ω‖^2 := by
  dsimp only
  let Ψ := genuineProductWave (fun _ : N=>Ω)
  let v (j : N) := copiedObservable j A Ψ
  have he : ⟪∑ j,v j,∑ j,v j⟫_ℂ=(Fintype.card N : ℂ)*((‖A Ω‖ : ℂ)^2) := by
    rw [sum_inner]
    simp_rw [inner_sum]
    have hj (j : N) : (∑ k,⟪v j,v k⟫_ℂ)=⟪v j,v j⟫_ℂ := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        exact original_copied_excitation_product_orthogonal Ω A hcenter j k hkj.symm
      · intro h
        exact False.elim (h (Finset.mem_univ j))
    have hv (j : N) : ⟪v j,v j⟫_ℂ=((‖A Ω‖ : ℂ)^2) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ)]
      have he := original_copied_excitation_product_norm_sq Ω hΩ A j
      change ‖v j‖^2=‖A Ω‖^2 at he
      have hn : ‖v j‖=‖A Ω‖ := by
        calc
          _ = Real.sqrt (‖v j‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt (‖A Ω‖^2) := congrArg Real.sqrt he
          _ = _ := Real.sqrt_sq (norm_nonneg _)
      change (Complex.ofReal ‖v j‖)^2=(Complex.ofReal ‖A Ω‖)^2
      rw [hn]
    simp only [hj,hv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change ‖∑ j,v j‖^2=_
  rw [inner_self_eq_norm_sq_to_K (𝕜:=ℂ)] at he
  apply Complex.ofReal_injective
  push_cast
  exact he

#print axioms original_product_wave_inner
#print axioms original_copied_operator_on_actual_product
#print axioms original_copied_excitation_product_orthogonal
#print axioms original_product_centered_lever_variance
end SAQG.Quantum.Section07
