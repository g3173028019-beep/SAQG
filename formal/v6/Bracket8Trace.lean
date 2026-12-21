import Bracket8

/-! §8.6, the trace-coefficient diagnostic. When the trace coefficient
is displaced, the gradient is that of a weight-one scalar density. -/
namespace SAQG.Sections.Gravity.CompactADM
open Matrix MeasureTheory Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3500000

def traceDensity (q P : Field) (x : X) : ℝ := trace (q x*P x)

/-- Contravariant inverse-metric compatibility in the same chart. -/
def inverseCompatible (Γ : Christoffel) (u : Field) : Prop :=
  ∀ i l j x,d i (entry u l j) x + (∑ k,Γ x l i k*u x k j) + (∑ k,Γ x j i k*u x l k)=0

def raisedDensityGradient (Γ : Christoffel) (u : Field) (t : X→ℝ) (j : I) (x : X) :=
  ∑ i,u x i j*(d i t x-(∑ k,Γ x k i k)*t x)

theorem trace_density_smooth (q P : Field)
    (hq : ∀ i j,ContDiff ℝ 1 (entry q i j)) (hp : ∀ i j,ContDiff ℝ 1 (entry P i j)) :
    ContDiff ℝ 1 (traceDensity q P) := by
  have e : traceDensity q P=(fun x=>∑ i,∑ j,entry q i j x*entry P j i x) := by
    funext x; simp only [traceDensity,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,entry]
  rw [e]
  exact ContDiff.sum fun i _=>ContDiff.sum fun j _=>(hq i j).mul (hp j i)

theorem trace_density_divergence (Γ : Christoffel) (u : Field) (t : X→ℝ)
    (comp : inverseCompatible Γ u) (hu : ∀ i j,ContDiff ℝ 1 (entry u i j))
    (ht : ContDiff ℝ 1 t) (j : I) (x : X) :
    densityDiv Γ (fun y=>t y • u y) j x=raisedDensityGradient Γ u t j x := by
  apply Finset.sum_congr rfl
  intro i _
  have deriv : d i (entry (fun y=>t y • u y) i j) x =
      t x*d i (entry u i j) x+u x i j*d i t x := by
    change fderiv ℝ (t*entry u i j) x (unitAxis i)=_
    rw [((ht.differentiable (by norm_num) x).hasFDerivAt.mul
      ((hu i j).differentiable (by norm_num) x).hasFDerivAt).fderiv]
    rfl
  rw [deriv]
  have a : (∑ k,Γ x i i k*(t x • u x) k j)=t x*(∑ k,Γ x i i k*u x k j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>by rw [Matrix.smul_apply,smul_eq_mul]; ring
  have b : (∑ k,Γ x j i k*(t x • u x) i k)=t x*(∑ k,Γ x j i k*u x i k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>by rw [Matrix.smul_apply,smul_eq_mul]; ring
  rw [a,b,←Finset.sum_mul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  linear_combination t x * comp i i j x

theorem trace_residue_point (q u P A HN HM : Mat) (f lam N M : ℝ)
    (qu : q*u=1) (uq : u*q=1) (hf : f≠0) :
    canonicalPairing q u P A HN HM f lam N M -
      canonicalPairing q u P A HN HM f (1/2) N M =
    2*(2*lam-1)*(N*trace (HM*(trace (q*P) • u))-M*trace (HN*(trace (q*P) • u))) := by
  rw [antisymmetrized_pairing _ _ _ _ _ _ _ _ _ _ qu uq hf,einstein_pairing _ _ _ _ _ _ _ _ _ qu uq hf,
    Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    trace_mul_comm HM u,trace_mul_comm HN u]
  ring

theorem compact_trace_residue
    (Γ : Christoffel) (q u P A : Field) (f N M : X→ℝ) (lam : ℝ)
    (qu : ∀ x,q x*u x=1) (uq : ∀ x,u x*q x=1) (hf : ∀ x,f x≠0)
    (tf : torsionFree Γ) (cΓ : ∀ k i j,Continuous fun x=>Γ x k i j)
    (comp : inverseCompatible Γ u) (usym : ∀ x i j,u x i j=u x j i)
    (hu : ∀ i j,ContDiff ℝ 1 (entry u i j)) (hq : ∀ i j,ContDiff ℝ 1 (entry q i j))
    (hp : ∀ i j,ContDiff ℝ 1 (entry P i j))
    (hN : ContDiff ℝ 2 N) (hM : ContDiff ℝ 2 M)
    (kN : HasCompactSupport N) (kM : HasCompactSupport M) :
    let B := fun l x=>canonicalPairing (q x) (u x) (P x) (A x) (hess Γ N x) (hess Γ M x) (f x) l (N x) (M x)
    Integrable (fun x=>B lam x-B (1/2) x) ∧
    (∫ x,B lam x-B (1/2) x)=
      -2*(2*lam-1)*∫ x,∑ j,lapseWord N M j x*raisedDensityGradient Γ u (traceDensity q P) j x := by
  intro B
  let t := traceDensity q P
  let Z := fun x=>t x • u x
  let V := lapseWord N M
  have ht := trace_density_smooth q P hq hp
  have zsym (x : X) (i j : I) : Z x i j=Z x j i := by
    change t x*u x i j=t x*u x j i
    rw [usym x i j]
  have hZ (i j : I) : ContDiff ℝ 1 (entry Z i j) := ht.mul (hu i j)
  obtain ⟨reg,_,ibp⟩ := compact_density_integration_by_parts Γ Z V tf cΓ hZ (word_smooth hN hM) (word_compact kN kM)
  have e : (fun x=>B lam x-B (1/2) x)=(fun x=>2*(2*lam-1)*(fluxGradient Z V x-fluxConnection Γ Z V x)) := by
    funext x
    exact (trace_residue_point (q x) (u x) (P x) (A x) (hess Γ N x) (hess Γ M x)
      (f x) lam (N x) (M x) (qu x) (uq x) (hf x)).trans
      (congrArg (fun y : ℝ=>2*(2*lam-1)*y) (bracket_density_reduction Γ Z zsym hN hM x))
  have eq : fluxDiv Γ Z V=(fun x=>∑ j,lapseWord N M j x*raisedDensityGradient Γ u t j x) := by
    funext x
    exact Finset.sum_congr rfl fun j _=>congrArg (fun y=>V j x*y) (trace_density_divergence Γ u t comp hu ht j x)
  rw [e]
  refine ⟨reg.const_mul _,?_⟩
  rw [integral_const_mul,ibp,eq]
  dsimp only [t]
  ring

#print axioms trace_density_smooth
#print axioms trace_density_divergence
#print axioms trace_residue_point
#print axioms compact_trace_residue
end
end SAQG.Sections.Gravity.CompactADM
