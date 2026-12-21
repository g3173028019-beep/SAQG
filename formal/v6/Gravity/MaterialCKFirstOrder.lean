import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! §9 (2693–2726), first-order analytic reduction. The independent
transverse jet variables use only their first transverse derivatives.
For a supplied solution, the spurious variables have zero evolution
defect with correct actual initial data. No analytic existence assumed
in the theorem of equivalence, and none asserted by it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
open Set Filter
open scoped Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialCKFirstOrder

variable {P E I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def evolutionAxis : ℝ×P := (1,0)
def transverseAxis (u : P) : ℝ×P := (0,u)

def readPartial (X : ℝ×P→E) (v : ℝ×P) (q : ℝ×P) : E := fderiv ℝ X q v

theorem original_ck_partial_analytic [CompleteSpace E] {X : ℝ×P→E} {q : ℝ×P}
    (hX : AnalyticAt ℝ X q) (v : ℝ×P) :
    AnalyticAt ℝ (readPartial X v) q := by
  let ev : ((ℝ×P)→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.apply ℝ E v
  exact (ev.analyticAt (fderiv ℝ X q)).comp hX.fderiv

private theorem partial_commutes [CompleteSpace E] {X : ℝ×P→E} {q : ℝ×P}
    (hX : AnalyticAt ℝ X q) (v w : ℝ×P) :
    readPartial (readPartial X v) w q = readPartial (readPartial X w) v q := by
  let ev (i : ℝ×P) : ((ℝ×P)→L[ℝ]E)→L[ℝ]E :=
    ContinuousLinearMap.apply ℝ E i
  have hre (i j : ℝ×P) :
      readPartial (readPartial X i) j q = fderiv ℝ (fderiv ℝ X) q j i :=
    congrArg (fun A : (ℝ×P)→L[ℝ]E => A j)
      ((ev i).hasFDerivAt.comp q hX.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [hre,hre]
  exact hX.contDiffAt.isSymmSndFDerivAt_of_omega w v

private theorem derivative_on_evolution_line {X : ℝ×P→E} {t : ℝ} {p : P}
    (hX : DifferentiableAt ℝ X (t,p)) :
    HasDerivAt (fun r=>X (r,p)) (readPartial X evolutionAxis (t,p)) t := by
  have hc : HasDerivAt (fun r : ℝ=>(r,p)) (evolutionAxis (P:=P)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
  exact hX.hasFDerivAt.comp_hasDerivAt t hc

def CKLowerRhs (P E I : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ℝ×P) → E → E → (I→E) → (I→I→E) → (I→E) → E

/-- An extended first-order solution has only transverse derivatives on
the unknown side of the solved right-hand side. -/
def CKFirstOrderAt (u : I→P) (F : CKLowerRhs P E I)
    (X V : ℝ×P→E) (W : I→ℝ×P→E) (q : ℝ×P) : Prop :=
  readPartial X evolutionAxis q = V q ∧
  (∀ i, readPartial (W i) evolutionAxis q = readPartial V (transverseAxis (u i)) q) ∧
  readPartial V evolutionAxis q =
    F q (X q) (V q) (fun i=>W i q)
      (fun i j=>readPartial (W j) (transverseAxis (u i)) q)
      (fun i=>readPartial V (transverseAxis (u i)) q)

def CKSecondOrderAt (u : I→P) (F : CKLowerRhs P E I)
    (X : ℝ×P→E) (q : ℝ×P) : Prop :=
  readPartial (readPartial X evolutionAxis) evolutionAxis q =
    F q (X q) (readPartial X evolutionAxis q)
      (fun i=>readPartial X (transverseAxis (u i)) q)
      (fun i j=>readPartial (readPartial X (transverseAxis (u j))) (transverseAxis (u i)) q)
      (fun i=>readPartial (readPartial X evolutionAxis) (transverseAxis (u i)) q)

/-- Exact enlarged form of any analytic second-order solution. -/
theorem original_ck_second_to_first [CompleteSpace E] (u : I→P) (F : CKLowerRhs P E I)
    {X : ℝ×P→E} {q : ℝ×P} (hX : AnalyticAt ℝ X q)
    (h : CKSecondOrderAt u F X q) :
    CKFirstOrderAt u F X (readPartial X evolutionAxis)
      (fun i=>readPartial X (transverseAxis (u i))) q :=
  ⟨rfl,fun i=>partial_commutes hX (transverseAxis (u i)) evolutionAxis,h⟩

omit [NormedSpace ℝ P] in
private theorem eventual_tube_eq {A : Type*} {f g : ℝ×P→A}
    {a b t : ℝ} {O : Set P} {p : P} (ho : IsOpen O)
    (h : ∀ s∈Ioo a b, ∀ x∈O, f (s,x)=g (s,x))
    (ht : t∈Ioo a b) (hp : p∈O) : f=ᶠ[𝓝 (t,p)]g := by
  filter_upwards [(isOpen_Ioo.prod ho).mem_nhds (show (t,p)∈Ioo a b×ˢO from ⟨ht,hp⟩)]
    with q hq
  exact h q.1 hq.1 q.2 hq.2

/-- Exact return to the second-order equation on a common local tube.
Zero derivative defect is proved by mixed-partial symmetry and propagated
using the actual initial restriction. It is not a PDE existence result. -/
theorem original_ck_first_to_second [CompleteSpace E] (u : I→P) (F : CKLowerRhs P E I)
    {X V : ℝ×P→E} {W : I→ℝ×P→E} {a b t₀ : ℝ} {O : Set P}
    (ho : IsOpen O) (h₀ : t₀∈Ioo a b)
    (hX : ∀ t∈Ioo a b, ∀ p∈O, AnalyticAt ℝ X (t,p))
    (hW : ∀ t∈Ioo a b, ∀ p∈O, ∀ i, DifferentiableAt ℝ (W i) (t,p))
    (hs : ∀ t∈Ioo a b, ∀ p∈O, CKFirstOrderAt u F X V W (t,p))
    (hw₀ : ∀ p∈O, ∀ i, W i (t₀,p)=readPartial X (transverseAxis (u i)) (t₀,p)) :
    ∀ t∈Ioo a b, ∀ p∈O,
      (∀ i, W i (t,p)=readPartial X (transverseAxis (u i)) (t,p)) ∧
      CKSecondOrderAt u F X (t,p) := by
  have hV : ∀ t∈Ioo a b, ∀ p∈O, readPartial X evolutionAxis (t,p)=V (t,p) :=
    fun t ht p hp=>(hs t ht p hp).1
  have hD : ∀ t∈Ioo a b, ∀ p∈O, ∀ i,
      readPartial (W i) evolutionAxis (t,p)=
        readPartial (readPartial X (transverseAxis (u i))) evolutionAxis (t,p) := by
    intro t ht p hp i
    have he := (eventual_tube_eq ho hV ht hp).fderiv_eq (𝕜:=ℝ)
    have he' : readPartial (readPartial X evolutionAxis) (transverseAxis (u i)) (t,p)=
        readPartial V (transverseAxis (u i)) (t,p) :=
      congrArg (fun M : (ℝ×P)→L[ℝ]E=>M (transverseAxis (u i))) he
    exact ((hs t ht p hp).2.1 i).trans
      (he'.symm.trans (partial_commutes (hX t ht p hp) evolutionAxis (transverseAxis (u i))))
  have hEq : ∀ t∈Ioo a b, ∀ p∈O, ∀ i, W i (t,p)=
      readPartial X (transverseAxis (u i)) (t,p) := by
    intro t ht p hp i
    let f : ℝ→E := fun r=>W i (r,p)
    let g : ℝ→E := fun r=>readPartial X (transverseAxis (u i)) (r,p)
    have hf (r : ℝ) (hr : r∈Ioo a b) :=
      derivative_on_evolution_line (hW r hr p hp i)
    have hg (r : ℝ) (hr : r∈Ioo a b) := derivative_on_evolution_line
      (original_ck_partial_analytic (hX r hr p hp) (transverseAxis (u i))).differentiableAt
    have eq : (Ioo a b).EqOn f g := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun r hr=>(hf r hr).differentiableAt.differentiableWithinAt)
      (fun r hr=>(hg r hr).differentiableAt.differentiableWithinAt)
      (fun r hr=>(hf r hr).deriv.trans ((hD r hr p hp i).trans (hg r hr).deriv.symm))
      h₀ (hw₀ p hp i)
    exact eq ht
  intro t ht p hp
  refine ⟨hEq t ht p hp,?_⟩
  have hDV (v : ℝ×P) : readPartial V v (t,p)=
      readPartial (readPartial X evolutionAxis) v (t,p) :=
    congrArg (fun M : (ℝ×P)→L[ℝ]E=>M v) ((eventual_tube_eq ho hV ht hp).fderiv_eq (𝕜:=ℝ)).symm
  have hDW (i j : I) : readPartial (W j) (transverseAxis (u i)) (t,p)=
      readPartial (readPartial X (transverseAxis (u j))) (transverseAxis (u i)) (t,p) :=
    congrArg (fun M : (ℝ×P)→L[ℝ]E=>M (transverseAxis (u i)))
      ((eventual_tube_eq ho (fun s hrs z hz=>hEq s hrs z hz j) ht hp).fderiv_eq (𝕜:=ℝ))
  have hh := (hs t ht p hp).2.2
  rw [hDV evolutionAxis,←hV t ht p hp] at hh
  simpa only [CKSecondOrderAt,hDV,hDW,hEq t ht p hp] using hh

#print axioms original_ck_partial_analytic
#print axioms original_ck_second_to_first
#print axioms original_ck_first_to_second
end SAQG.Sections.Gravity.MaterialCKFirstOrder
