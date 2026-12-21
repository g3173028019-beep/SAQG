import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! The mixed tidal tensor is evaluated from the literal source operator.
Projected on two incident Weyl waves its kinematic improvement is fixed:
the product has total momentum k, while its first two terms carry r⊗r.
The current is transverse/traceless also for virtual invariant mass. -/
namespace SAQG.Release.Section33
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Covector := Fin 4→ℝ
abbrev TidalMetric := Matrix (Fin 4) (Fin 4) ℝ
abbrev TidalTensor := Matrix (Fin 4) (Fin 4) ℝ

def tidalPair (γ : TidalMetric) (k r : Covector) : ℝ :=
  ∑ i,∑ j,γ i j*k j*r i

def tidalRaise (γ : TidalMetric) (k : Covector) : Covector := γ *ᵥ k

def tidalTrace (γ : TidalMetric) (X : TidalTensor) : ℝ :=
  ∑ i,∑ j,γ i j*X j i

def tidalDivergence (γ : TidalMetric) (k : Covector) (X : TidalTensor) : Covector :=
  fun j=>∑ i,(tidalRaise γ k) i*X i j

def tidalMixedOperator (η γ : TidalMetric) (p q : Covector) (w : ℝ) : TidalTensor :=
  let k : Covector := p+q
  Matrix.of fun i j=>
    ((-(p i*q j+q i*p j))*w-(-(p i*p j+q i*q j))*w-
      (η i j*(-tidalPair γ k k)*2*w-(-k i*k j)*2*w)/6)/2

def tidalCurrent (η : TidalMetric) (k r : Covector) (s w : ℝ) : TidalTensor :=
  Matrix.of fun i j => (r i*r j-(s*η i j+k i*k j)/3)*w/2

theorem actual_tidal_mixed_operator_exact (η γ : TidalMetric) (p q : Covector) (w s : ℝ)
    (hk : tidalPair γ (p+q) (p+q)= -s) :
    tidalMixedOperator η γ p q w=tidalCurrent η (p+q) (p-q) s w := by
  ext i j
  change ((-(p i*q j+q i*p j))*w-(-(p i*p j+q i*q j))*w-
      (η i j*(-tidalPair γ (p+q) (p+q))*2*w-(-(p i+q i)*(p j+q j))*2*w)/6)/2=
    ((p i-q i)*(p j-q j)-(s*η i j+(p i+q i)*(p j+q j))/3)*w/2
  rw [hk]
  ring

private theorem tidalPair_is_raised_dot (γ : TidalMetric) (k r : Covector) :
    tidalPair γ k r=∑ i,(tidalRaise γ k) i*r i := by
  unfold tidalPair tidalRaise
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]

private theorem tidal_trace_metric (η γ : TidalMetric) (h : γ*η=1) :
    tidalTrace γ η=4 := by
  unfold tidalTrace
  calc
    _ = ∑ i,(γ*η) i i := by rfl
    _ = 4 := by simp [h]

private theorem tidal_div_metric (η γ : TidalMetric) (k : Covector)
    (S : ηᵀ=η) (h : η*γ=1) (j : Fin 4) :
    (∑ i,(tidalRaise γ k) i*η i j)=k j := by
  have E (i : Fin 4) : η i j=η j i :=
    congrArg (fun M : TidalMetric=>M j i) S
  simp_rw [E,mul_comm _ (η j _)]
  change (η *ᵥ (γ *ᵥ k)) j=k j
  rw [mulVec_mulVec,h,one_mulVec]

private def tidalDyad (v : Covector) : TidalTensor := Matrix.of fun i j=>v i*v j

private def tidalTraceLinear (γ : TidalMetric) : TidalTensor→ₗ[ℝ]ℝ where
  toFun := tidalTrace γ
  map_add' X Y := by
    unfold tidalTrace
    simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    unfold tidalTrace
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

private def tidalDivergenceLinear (γ : TidalMetric) (k : Covector) (j : Fin 4) :
    TidalTensor→ₗ[ℝ]ℝ where
  toFun X := tidalDivergence γ k X j
  map_add' X Y := by
    unfold tidalDivergence
    simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a X := by
    unfold tidalDivergence
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl; intro i _
    ring

private theorem tidal_trace_dyad (γ : TidalMetric) (v : Covector) :
    tidalTraceLinear γ (tidalDyad v)=tidalPair γ v v := by
  change (∑ i,∑ j,γ i j*(v j*v i))=∑ i,∑ j,γ i j*v j*v i
  simp only [mul_assoc]

private theorem tidal_div_dyad (γ : TidalMetric) (k v : Covector) (j : Fin 4) :
    tidalDivergenceLinear γ k j (tidalDyad v)=tidalPair γ k v*v j := by
  rw [tidalPair_is_raised_dot]
  change (∑ i,(tidalRaise γ k) i*(v i*v j))=_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem actual_tidal_current_transverse_traceless (η γ : TidalMetric) (k r : Covector)
    (s w : ℝ) (sym : ηᵀ=η) (hi : η*γ=1) (hi' : γ*η=1)
    (hk : tidalPair γ k k= -s) (hr : tidalPair γ r r=s) (hkr : tidalPair γ k r=0) :
    tidalTrace γ (tidalCurrent η k r s w)=0 ∧
      tidalDivergence γ k (tidalCurrent η k r s w)=0 := by
  have E : tidalCurrent η k r s w=(w/2) • (tidalDyad r-(1/3:ℝ) • (s • η+tidalDyad k)) := by
    ext i j
    change (r i*r j-(s*η i j+k i*k j)/3)*w/2=
      (w/2)*(r i*r j-(1/3)*(s*η i j+k i*k j))
    ring
  rw [E]
  constructor
  · change tidalTraceLinear γ _=0
    have G : tidalTraceLinear γ η=4 := tidal_trace_metric η γ hi'
    simp only [map_smul,map_sub,map_add,smul_eq_mul,tidal_trace_dyad,G,hk,hr]
    ring
  · funext j
    change tidalDivergenceLinear γ k j _=0
    have G : tidalDivergenceLinear γ k j η=k j := tidal_div_metric η γ k sym hi j
    simp only [map_smul,map_sub,map_add,smul_eq_mul,tidal_div_dyad,G,hk,hkr]
    ring

#print axioms actual_tidal_mixed_operator_exact
#print axioms actual_tidal_current_transverse_traceless
end
end SAQG.Release.Section33
