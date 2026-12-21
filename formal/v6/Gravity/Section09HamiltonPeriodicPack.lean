import Gravity.Section09HamiltonTameCalculus

/-! Exact packing into the same smooth periodic space. The inverse to
evaluation is only used on actual smooth deck-invariant sections. -/
noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace SAQG.Sections.Gravity.Hamilton09

variable {I E V : Type*} [Fintype I]
  [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [AddCommGroup V] [Module ℝ V]

def RealTorusCinf.pack (S : RealTorusCinf I E) (f : TorusCover → I → ℝ)
    (h : ContDiff ℝ ∞ f) (deck : ∀ x k, f (x+torusLattice k)=f x) : E :=
  Classical.choose (S.realizesAll f h deck)

@[simp] theorem RealTorusCinf.read_pack (S : RealTorusCinf I E)
    (f : TorusCover → I → ℝ) (h : ContDiff ℝ ∞ f)
    (deck : ∀ x k, f (x+torusLattice k)=f x) :
    S.read (S.pack f h deck)=f :=
  Classical.choose_spec (S.realizesAll f h deck)

/-- The section representing a readout is genuinely linear in the request,
even when its smoothness and deck witnesses were proved separately for
each request. -/
def RealTorusCinf.packLinear (S : RealTorusCinf I E)
    (f : V →ₗ[ℝ] (TorusCover → I → ℝ))
    (h : ∀ v, ContDiff ℝ ∞ (f v))
    (deck : ∀ v x k, f v (x+torusLattice k)=f v x) : V →ₗ[ℝ] E where
  toFun v := S.pack (f v) (h v) (deck v)
  map_add' a b := S.separate (by simp)
  map_smul' t a := S.separate (by simp)

@[simp] theorem RealTorusCinf.read_packLinear (S : RealTorusCinf I E)
    (f : V →ₗ[ℝ] (TorusCover → I → ℝ))
    (h : ∀ v, ContDiff ℝ ∞ (f v))
    (deck : ∀ v x k, f v (x+torusLattice k)=f v x) (v : V) :
    S.read (S.packLinear f h deck v)=f v :=
  S.read_pack (f v) (h v) (deck v)

#print axioms RealTorusCinf.read_packLinear
end SAQG.Sections.Gravity.Hamilton09
