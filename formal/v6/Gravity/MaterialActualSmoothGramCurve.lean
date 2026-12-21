import Gravity.MaterialActualTameSmoothCoefficients

/-! Covariant product-target metric response for a genuine smooth
laboratory / compact field curve. Unlike the preparation proof, the
perturbed fields may be merely smooth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Matrix Filter
open scoped BigOperators Topology ContDiff Matrix Matrix.Norms.Operator
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_physical_line {f : H→E} {x : H} (h : DifferentiableAt ℝ f x) (u : H) :
    HasDerivAt (fun t=>f (straight x u t)) (fderiv ℝ f x u) 0 := by
  have l : HasDerivAt (straight x u) u 0 := by
    change HasDerivAt (fun t : ℝ=>x+t • u) u 0
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp [straight])

private theorem smooth_physical_mixed {f : H→E} {x : H}
    (hf : ContDiffAt ℝ ∞ f x) (u v : H) :
    fderiv ℝ (fun p=>fderiv ℝ f p v) x u=fderiv ℝ (fderiv ℝ f) x u v := by
  let ev : (H→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.applyₗ E (RingHom.id ℝ) v
  have hd := (hf.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).differentiableAt (by simp)
  exact congrArg (fun g : H→L[ℝ]E=>g u) (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv

private theorem smooth_compact_physical_mixed (U C : H→M3) (x u v : H)
    (hU : ContDiffAt ℝ ∞ U x) (hC : ContDiffAt ℝ ∞ C x)
    (hInv : ∀ᶠ q in 𝓝 x,C q*U q=1) :
    fderiv ℝ (lieRate U C v) x u=C x*fderiv ℝ (fderiv ℝ U) x u v-
      lieRate U C u x*lieRate U C v x := by
  have dc := smooth_physical_line (hC.differentiableAt (by simp)) u
  have du := smooth_physical_line (hU.differentiableAt (by simp)) u
  have dv := (hU.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).clm_apply
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : H=>v) x)
  have dv' := smooth_physical_line (dv.differentiableAt (by simp)) u
  rw [smooth_physical_mixed hU u v] at dv'
  have hI : ∀ᶠ s in 𝓝 (0:ℝ),C (straight x u s)*U (straight x u s)=1 := by
    have hT : Tendsto (straight x u) (𝓝 0) (𝓝 x) := by
      have L := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
      change Tendsto (fun t : ℝ=>x+t • u) (𝓝 0) (𝓝 x)
      simpa [id_eq] using L.continuousAt.tendsto
    exact hT.eventually hInv
  have hi : U (straight x u 0)*C (straight x u 0)=1 := by
    simpa only [straight,zero_smul,add_zero] using mul_eq_one_comm.mp hInv.self_of_nhds
  have A := actual_left_log_rate du dc dv' hI hi
  have hL : ContDiffAt ℝ ∞ (lieRate U C v) x :=
    hC.mul ((hU.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).clm_apply
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : H=>v) x))
  have B := smooth_physical_line (E:=M3) (hL.differentiableAt (by simp)) u
  have P : straight x u 0=x := by simp [straight]
  rw [P] at A
  exact B.unique A

theorem original_smooth_material_torsion_free {F : H→Laboratory} {U C : H→M3} {x : H}
    (h : MaterialSmoothFieldAt F U C x) (hInv : ∀ᶠ q in 𝓝 x,C q*U q=1) (u v : H) :
    secondForm F U C u v x=secondForm F U C v u x := by
  apply Prod.ext
  · funext i
    have hs := (h.lab i).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2≤∞)
    change fderiv ℝ (fun p=>fderiv ℝ (fun z=>F z i) p v) x u=
      fderiv ℝ (fun p=>fderiv ℝ (fun z=>F z i) p u) x v
    rw [smooth_physical_mixed (h.lab i),smooth_physical_mixed (h.lab i),hs.eq u v]
  · have hu := smooth_compact_physical_mixed U C x u v h.compact h.inverse hInv
    have hv := smooth_compact_physical_mixed U C x v u h.compact h.inverse hInv
    have hs := h.compact.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2≤∞)
    change compactCovRate (lieRate U C u x) (lieRate U C v x) (fderiv ℝ (lieRate U C v) x u)=
      compactCovRate (lieRate U C v x) (lieRate U C u x) (fderiv ℝ (lieRate U C u) x v)
    rw [hu,hv]
    have hEq := congrArg (fun K : M3=>C x*K) (hs.eq u v)
    erw [hEq]
    have alg (D A B : M3) :
        D-A+(1/2:ℝ) • (A-B)=D-B+(1/2:ℝ) • (B-A) := by module
    exact alg _ _ _

/-- The derivative is the actual metric differential applied to the
time tangent of the smooth field, by smooth torsion-freeness and exact
metric compatibility. No prescribed metric derivative is assumed. -/
theorem original_smooth_material_gram_direction_derivative
    (κ : ℝ) {F : H→Laboratory} {U C : H→M3} {q : H}
    (h : MaterialSmoothFieldAt F U C q) (hInv : ∀ᶠ x in 𝓝 q,C x*U x=1) (i j u : H) :
    HasDerivAt (fun t=>inducedGram κ F U C i j (straight q u t))
      (materialMetricVariation κ F U C (targetVelocity F U C u) i j q) 0 := by
  have I := material_smooth_target_velocity h i
  have J := material_smooth_target_velocity h j
  have lab (v : H) (k : Fin 5) : HasDerivAt (fun t=>(targetVelocity F U C v (straight q u t)).1 k)
      ((secondForm F U C u v q).1 k) 0 :=
    smooth_physical_line (((material_smooth_target_velocity h v).1 k).differentiableAt (by simp)) u
  have co (v : H) : HasDerivAt (fun t=>(targetVelocity F U C v (straight q u t)).2)
      ((secondForm F U C u v q).2-(1/2:ℝ) • bracket (lieRate U C u q)
        (targetVelocity F U C v (straight q u 0)).2) 0 := by
    have A := smooth_physical_line (E:=M3)
      ((material_smooth_target_velocity h v).2.differentiableAt (by simp)) u
    have Z : (secondForm F U C u v q).2-(1/2:ℝ) • bracket (lieRate U C u q)
        (targetVelocity F U C v (straight q u 0)).2 =
        fderiv ℝ (fun x=>(targetVelocity F U C v x).2) q u := by
      change (fderiv ℝ (fun x=>(targetVelocity F U C v x).2) q u+
        (1/2:ℝ) • bracket (lieRate U C u q) (targetVelocity F U C v q).2)-
        (1/2:ℝ) • bracket (lieRate U C u q) (targetVelocity F U C v (straight q u 0)).2=_
      simp only [straight,zero_smul,add_zero,add_sub_cancel_right]
    rw [Z]
    exact A
  have D := ordinary_laboratory_pair_derivative κ (lab i) (lab j) (co i) (co j)
  simp only [straight,zero_smul,add_zero] at D
  have A := original_smooth_material_torsion_free h hInv u i
  have B := original_smooth_material_torsion_free h hInv u j
  rw [A,B] at D
  exact D

#print axioms original_smooth_material_torsion_free
#print axioms original_smooth_material_gram_direction_derivative
end SAQG.Sections.Gravity.MaterialGramConnection
