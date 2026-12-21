import Gravity.MaterialGramConnection

/-! The actual commutator of two raised target covariant derivatives in
ordinary fixed directions. Flat Cartesian curvature vanishes and the
compact curvature is the exact two-bracket expression. -/

open Matrix Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialGramConnection
open SAQG.Quantum.CompactReference
open SAQG.Quantum.MaterialSpatialRank
open SAQG.Sections.Gravity.MaterialSecondJets
noncomputable section
set_option maxHeartbeats 1100000
set_option linter.constructorNameAsVariable false

section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem path_deriv (x u : H) : HasDerivAt (straight x u) u 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add x
  change HasDerivAt (straight x u) (1 • u) 0 at h
  simpa only [one_smul] using h

private theorem fbracket_derivative {f g : H→M3} {x u : H}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    fderiv ℝ (fun q => bracket (f q) (g q)) x u=
      bracket (fderiv ℝ f x u) (g x)+bracket (f x) (fderiv ℝ g x u) := by
  have hf' := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hg' := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hfg : AnalyticAt ℝ (fun q => bracket (f q) (g q)) x := (hf.mul hg).sub (hg.mul hf)
  have hfGr := hfg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hprod := (hf'.fun_mul hg').fun_sub (hg'.fun_mul hf')
  have H := hfGr.unique hprod
  simp only [Function.comp_apply,straight,zero_smul,add_zero] at H
  erw [H]
  unfold bracket
  have rearrange (a b c d : M3) : a+b-(c+d)=(a-d)+(b-c) := by abel
  exact rearrange _ _ _ _

private theorem derivative_add_smul {f g : H→M3} {x u : H} (a : ℝ)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    fderiv ℝ (fun q => f q+a • g q) x u=
      fderiv ℝ f x u+a • fderiv ℝ g x u := by
  have hf' := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hg' := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  have hfg : AnalyticAt ℝ (fun q => f q+a • g q) x :=
    hf.add ((analyticAt_const : AnalyticAt ℝ (fun _ : H => a) x).smul hg)
  have ht := hfg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path_deriv x u) (by simp [straight])
  exact ht.unique (hf'.fun_add (hg'.const_smul a))

private theorem second_direct {f : H→M3} {x u v : H}
    (hf : AnalyticAt ℝ f x) :
    fderiv ℝ (fun q => fderiv ℝ f q v) x u = fderiv ℝ (fderiv ℝ f) x u v := by
  let ev : (H→L[ℝ]M3)→L[ℝ]M3 := ContinuousLinearMap.applyₗ M3 (RingHom.id ℝ) v
  have hd := (ev.hasFDerivAt.comp x hf.fderiv.differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun L : H→L[ℝ]M3 => L u) hd

private theorem partial_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : H→E} {x : H} (hf : AnalyticAt ℝ f x) (v : H) :
    AnalyticAt ℝ (fun q => fderiv ℝ f q v) x := by
  let ev : (H→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.applyₗ E (RingHom.id ℝ) v
  exact (ev.analyticAt (fderiv ℝ f x)).comp hf.fderiv

private theorem log_mixed {U C : H→M3} {x u v : H}
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x) :
    fderiv ℝ (lieRate U C v) x u=mixedLogRate U C u v x := by
  have hD := (lieRate_analytic hU hC v).differentiableAt.hasFDerivAt
  exact (hD.comp_hasDerivAt_of_eq 0 (path_deriv x u) (by simp [straight])).deriv.symm

private theorem twice_compact_form {U C : H→M3} {W : H→Tangent} {x u v : H}
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x) (hW : AnalyticTangent W x) :
    let J := lieRate U C
    let V := fun q => (W q).2
    (covariant U C (covariant U C W v) u x).2 =
      fderiv ℝ (fderiv ℝ V) x u v +
      (1/2:ℝ) • (bracket (mixedLogRate U C u v x) (V x)+bracket (J v x) (fderiv ℝ V x u)) +
      (1/2:ℝ) • bracket (J u x) (fderiv ℝ V x v+(1/2:ℝ) • bracket (J v x) (V x)) := by
  dsimp only
  let V : H→M3 := fun q => (W q).2
  let J := lieRate U C
  change fderiv ℝ (fun q => fderiv ℝ V q v+(1/2:ℝ) • bracket (J v q) (V q)) x u+
    (1/2:ℝ) • bracket (J u x) (fderiv ℝ V x v+(1/2:ℝ) • bracket (J v x) (V x)) = _
  have hV : AnalyticAt ℝ V x := hW.2
  have hJ : AnalyticAt ℝ (J v) x := lieRate_analytic hU hC v
  have hb : AnalyticAt ℝ (fun q => bracket (J v q) (V q)) x := (hJ.mul hV).sub (hV.mul hJ)
  erw [derivative_add_smul (x:=x) (u:=u) (1/2:ℝ) (partial_analytic (E:=M3) hV v) hb,
    second_direct (x:=x) (u:=u) (v:=v) hV,fbracket_derivative (x:=x) (u:=u) hJ hV,
    log_mixed (x:=x) (u:=u) (v:=v) hU hC]

private theorem bracket_add_right (X Y Z : M3) : bracket X (Y+Z)=bracket X Y+bracket X Z := by
  unfold bracket
  noncomm_ring
private theorem bracket_smul_right (a : ℝ) (X Y : M3) :
    bracket X (a • Y)=a • bracket X Y := by
  simp [bracket,smul_sub]
private theorem bracket_sub_left (X Y Z : M3) : bracket (X-Y) Z=bracket X Z-bracket Y Z := by
  unfold bracket
  noncomm_ring

private theorem compact_commutator_cancel (D P Q J K V X Y : M3) :
    (D+(1/2:ℝ) • (bracket P V+bracket K X)+(1/2:ℝ) •
      bracket J (Y+(1/2:ℝ) • bracket K V))-
      (D+(1/2:ℝ) • (bracket Q V+bracket J Y)+(1/2:ℝ) •
        bracket K (X+(1/2:ℝ) • bracket J V)) =
      (1/2:ℝ) • bracket (P-Q) V+
      (1/4:ℝ) • (bracket J (bracket K V)-bracket K (bracket J V)) := by
  simp only [bracket_add_right,bracket_smul_right,bracket_sub_left,smul_add,smul_sub,smul_smul]
  module

def targetCurvature (X Y V : Tangent) : Tangent :=
  (0,(-1/4:ℝ) • bracket (bracket X.2 Y.2) V.2)

/-- The computed covariant derivative commutator on a genuine moving
laboratory/compact field. No curvature or torsion equation is assumed. -/
theorem raised_target_curvature {U C : H→M3} {W : H→Tangent} {x : H}
    (hU : AnalyticAt ℝ U x) (hC : AnalyticAt ℝ C x)
    (hInv : ∀ᶠ q in 𝓝 x, C q*U q=1) (hW : AnalyticTangent W x) (u v : H) :
    covariant U C (covariant U C W v) u x-covariant U C (covariant U C W u) v x=
      targetCurvature (0,lieRate U C u x) (0,lieRate U C v x) (W x) := by
  apply Prod.ext
  · funext i
    change fderiv ℝ (fun q => fderiv ℝ (fun z => (W z).1 i) q v) x u-
      fderiv ℝ (fun q => fderiv ℝ (fun z => (W z).1 i) q u) x v=0
    let ev (w : H) : (H→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) w
    have he (w w' : H) :
        fderiv ℝ (fun q => fderiv ℝ (fun z => (W z).1 i) q w) x w'=
        fderiv ℝ (fderiv ℝ (fun z => (W z).1 i)) x w' w := by
      have h := ((ev w).hasFDerivAt.comp x (hW.1 i).fderiv.differentiableAt.hasFDerivAt).fderiv
      exact congrArg (fun L : H→L[ℝ]ℝ => L w') h
    have h : ContDiffAt ℝ ω (fun z => (W z).1 i) x := (hW.1 i).contDiffAt
    rw [he,he,h.isSymmSndFDerivAt_of_omega.eq u v,sub_self]
  · change (covariant U C (covariant U C W v) u x).2-
      (covariant U C (covariant U C W u) v x).2=
      (-1/4:ℝ) • bracket (bracket (lieRate U C u x) (lieRate U C v x)) (W x).2
    rw [twice_compact_form (u:=u) (v:=v) hU hC hW,
      twice_compact_form (u:=v) (v:=u) hU hC hW]
    dsimp only
    have h : ContDiffAt ℝ ω (fun q => (W q).2) x := hW.2.contDiffAt
    have hs := h.isSymmSndFDerivAt_of_omega.eq u v
    erw [hs]
    have hR := curvature_at_actual_compact_jet U C x u v (W x).2 hU hC hInv
    dsimp only at hR
    rw [←hR]
    exact compact_commutator_cancel _ _ _ _ _ _ _ _

end

theorem curvature_pair_exchange (κ : ℝ) (X Y Z : Tangent) :
    targetPair κ (targetCurvature X Y X) Z=targetPair κ (targetCurvature X Z X) Y := by
  have hInv (A B C : M3) : pair κ (bracket A B) C=pair κ A (bracket B C) := by
    unfold pair bracket
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub]
    rw [Matrix.mul_assoc A B C]
    have ht : (B*A*C).trace=(A*(C*B)).trace := by
      rw [Matrix.mul_assoc B A C,Matrix.trace_mul_comm B (A*C),Matrix.mul_assoc A C B]
    rw [ht]
  have hsym (A B : M3) : pair κ A B=pair κ B A := by unfold pair; rw [Matrix.trace_mul_comm]
  unfold targetPair targetCurvature
  simp only [laboratoryPair,Pi.zero_apply,zero_mul,neg_zero,zero_add]
  rw [pair_smul_left,pair_smul_left,hInv (bracket X.2 Y.2) X.2 Z.2,
    hInv (bracket X.2 Z.2) X.2 Y.2,hsym (bracket X.2 Y.2)]

#print axioms raised_target_curvature
#print axioms curvature_pair_exchange

end
end SAQG.Sections.Gravity.MaterialGramConnection

