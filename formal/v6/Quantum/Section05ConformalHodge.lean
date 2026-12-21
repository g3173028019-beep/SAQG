import Quantum.Section05HodgeShell
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! The true local de Rham/Hodge laws in every positive conformal
surface chart, with arbitrary C² density and real coefficient fields.
This is a chart assertion, separate from the global compact-resolvent
and Hodge-de Rham realization. -/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace SAQG.Quantum.Section05

abbrev LocalCoord := Fin 2→ℝ
abbrev LocalScalar := LocalCoord→ℝ
abbrev LocalOneForm := LocalScalar×LocalScalar
abbrev LocalTwoForm := LocalScalar

def hodgePartial (i : Fin 2) (f : LocalScalar) : LocalScalar :=
  fun x=>fderiv ℝ f x (Pi.single i 1)

def conformalD0 (f : LocalScalar) : LocalOneForm := (hodgePartial 0 f,hodgePartial 1 f)
def conformalD1 (A : LocalOneForm) : LocalTwoForm :=
  fun x=>hodgePartial 0 A.2 x-hodgePartial 1 A.1 x

def conformalStar0 (ρ f : LocalScalar) : LocalTwoForm := fun x=>ρ x*f x
def conformalStar1 (A : LocalOneForm) : LocalOneForm := (-A.2,A.1)
def conformalStar2 (ρ g : LocalScalar) : LocalScalar := fun x=>g x/ρ x

def conformalDelta1 (ρ : LocalScalar) (A : LocalOneForm) : LocalScalar :=
  fun x=>-(hodgePartial 0 A.1 x+hodgePartial 1 A.2 x)/ρ x
def conformalDelta2 (ρ : LocalScalar) (g : LocalTwoForm) : LocalOneForm :=
  (hodgePartial 1 (conformalStar2 ρ g),-hodgePartial 0 (conformalStar2 ρ g))

private theorem partial_neg (i : Fin 2) (f : LocalScalar) : hodgePartial i (-f)=-hodgePartial i f := by
  funext x
  simp [hodgePartial,fderiv_neg]

theorem actual_local_hodge_partial_commute (f : LocalScalar) (x : LocalCoord)
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    hodgePartial i (hodgePartial j f) x=hodgePartial j (hodgePartial i f) x := by
  have Hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiableAt (by norm_num)
  have Q (k l : Fin 2) :
      hodgePartial k (hodgePartial l f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    unfold hodgePartial
    rw [fderiv_clm_apply Hd (differentiableAt_const (Pi.single l (1:ℝ))),fderiv_const_apply]
    simp
  rw [Q,Q]
  exact hf.isSymmSndFDerivAt (by simp) _ _

theorem actual_conformal_exterior_complex (f : LocalScalar) (x : LocalCoord)
    (hf : ContDiffAt ℝ 2 f x) : conformalD1 (conformalD0 f) x=0 := by
  exact sub_eq_zero.mpr (actual_local_hodge_partial_commute f x hf 0 1)

theorem actual_conformal_codifferential_star (ρ : LocalScalar) (A : LocalOneForm)
    (g : LocalTwoForm) (x : LocalCoord) :
    conformalDelta1 ρ A x = -conformalStar2 ρ (conformalD1 (conformalStar1 A)) x ∧
      conformalDelta2 ρ g = (-(conformalStar1 (conformalD0 (conformalStar2 ρ g))).1,
        -(conformalStar1 (conformalD0 (conformalStar2 ρ g))).2) := by
  constructor
  · unfold conformalDelta1 conformalStar2 conformalD1 conformalStar1
    rw [partial_neg]
    change -(hodgePartial 0 A.1 x+hodgePartial 1 A.2 x)/ρ x =
      -((hodgePartial 0 A.1 x - -(hodgePartial 1 A.2 x))/ρ x)
    rw [sub_neg_eq_add,neg_div]
  · unfold conformalDelta2 conformalStar1 conformalD0
    simp

theorem actual_conformal_codifferential_complex (ρ g : LocalScalar) (x : LocalCoord)
    (hρ : ContDiffAt ℝ 2 ρ x) (hg : ContDiffAt ℝ 2 g x) (hp : 0<ρ x) :
    conformalDelta1 ρ (conformalDelta2 ρ g) x=0 := by
  have H : ContDiffAt ℝ 2 (conformalStar2 ρ g) x := hg.div hρ hp.ne'
  unfold conformalDelta1 conformalDelta2
  rw [partial_neg,actual_local_hodge_partial_commute (conformalStar2 ρ g) x H 0 1]
  change -(hodgePartial 1 (hodgePartial 0 (conformalStar2 ρ g)) x+
    -(hodgePartial 1 (hodgePartial 0 (conformalStar2 ρ g)) x))/ρ x=0
  rw [add_neg_cancel,neg_zero,zero_div]

private theorem partial_congr_open (U : Set LocalCoord) (hU : IsOpen U) (i : Fin 2)
    (f g : LocalScalar) (E : EqOn f g U) : EqOn (hodgePartial i f) (hodgePartial i g) U := by
  intro x hx
  have H : f=ᶠ[𝓝 x] g := mem_of_superset (hU.mem_nhds hx) E
  unfold hodgePartial
  rw [H.fderiv_eq]

/-- On a genuine conformal-chart domain, star intertwines the actual
scalar and top-form Hodge Laplacians, without a flat density or a
globally constant extension. -/
theorem actual_conformal_hodge_intertwining (U : Set LocalCoord) (hU : IsOpen U)
    (ρ f : LocalScalar) (hp : ∀ x∈U,0<ρ x) :
    EqOn (conformalD1 (conformalDelta2 ρ (conformalStar0 ρ f)))
      (conformalStar0 ρ (conformalDelta1 ρ (conformalD0 f))) U := by
  let g := conformalStar2 ρ (conformalStar0 ρ f)
  have E : EqOn g f U := by
    intro x hx
    change ρ x*f x/ρ x=f x
    field_simp [(hp x hx).ne']
  have Tj (i j : Fin 2) : EqOn (hodgePartial i (hodgePartial j g))
      (hodgePartial i (hodgePartial j f)) U :=
    partial_congr_open U hU i _ _ (partial_congr_open U hU j _ _ E)
  intro x hx
  unfold conformalD1 conformalDelta2
  rw [partial_neg]
  change -(hodgePartial 0 (hodgePartial 0 g) x)-hodgePartial 1 (hodgePartial 1 g) x =
    ρ x*(-(hodgePartial 0 (hodgePartial 0 f) x+hodgePartial 1 (hodgePartial 1 f) x)/ρ x)
  rw [Tj 0 0 hx,Tj 1 1 hx]
  field_simp [(hp x hx).ne']
  ring

#print axioms actual_conformal_exterior_complex
#print axioms actual_conformal_codifferential_star
#print axioms actual_conformal_codifferential_complex
#print axioms actual_conformal_hodge_intertwining
end SAQG.Quantum.Section05
