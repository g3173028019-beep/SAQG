import Quantum.Section05OpenClifford
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The generic real mass law's opposite first-order signs. The
eigenspaces are paired by the actual four-generator Clifford volume
operator, not by adjoining negative copies to the squared spectrum. -/
noncomputable section
open Set
namespace SAQG.Quantum.Section05

private theorem anti_three {R : Type*} [Ring R] (G A B C : R)
    (A' : A*G=-(G*A)) (B' : B*G=-(G*B)) (C' : C*G=-(G*C)) :
    (A*B*C)*G=-(G*(A*B*C)) := by
  calc
    _ = (A*B)*(C*G) := by noncomm_ring
    _ = -(A*(B*G)*C) := by rw [C']; noncomm_ring
    _ = (A*G)*B*C := by rw [B']; noncomm_ring
    _ = _ := by rw [A']; noncomm_ring

private theorem prefix_anti_alt {R : Type*} [Ring R] (G P : R)
    (H : P*G=-(G*P)) : (G*P)*G=-(G*(G*P)) := by
  calc
    _ = G*(P*G) := by noncomm_ring
    _ = _ := by rw [H,mul_neg]

def cliffordVolume {R : Type*} [Ring R] (G : Fin 4→R) : R := G 0*G 1*G 2*G 3

private theorem cliffordVolume_anticommute {R : Type*} [Ring R] (G : Fin 4→R)
    (H : ∀ i j,i≠j→G i*G j=-(G j*G i)) (i : Fin 4) :
    cliffordVolume G*G i=-(G i*cliffordVolume G) := by
  have hg (i j : Fin 4) (h : i≠j) : G i*G j=-(G j*G i) := H i j h
  fin_cases i
  · have E : cliffordVolume G=G 0*(G 1*G 2*G 3) := by unfold cliffordVolume; noncomm_ring
    rw [E]
    exact prefix_anti_alt _ _ (anti_three _ _ _ _ (hg 1 0 (by decide))
      (hg 2 0 (by decide)) (hg 3 0 (by decide)))
  · change cliffordVolume G*G 1=-(G 1*cliffordVolume G)
    have E : cliffordVolume G=-(G 1*(G 0*G 2*G 3)) := by
      unfold cliffordVolume
      rw [hg 0 1 (by decide)]
      noncomm_ring
    rw [E,neg_mul,mul_neg,neg_neg,
      prefix_anti_alt _ _ (anti_three _ _ _ _ (hg 0 1 (by decide))
        (hg 2 1 (by decide)) (hg 3 1 (by decide))),neg_neg]
  · have E : cliffordVolume G=G 2*(G 0*G 1*G 3) := by
      unfold cliffordVolume
      calc
        _ = G 0*(G 1*G 2)*G 3 := by noncomm_ring
        _ = -((G 0*G 2)*G 1*G 3) := by rw [hg 1 2 (by decide)]; noncomm_ring
        _ = _ := by rw [hg 0 2 (by decide)]; noncomm_ring
    rw [E]
    exact prefix_anti_alt _ _ (anti_three _ _ _ _ (hg 0 2 (by decide))
      (hg 1 2 (by decide)) (hg 3 2 (by decide)))
  · change cliffordVolume G*G 3=-(G 3*cliffordVolume G)
    have E : cliffordVolume G=-(G 3*(G 0*G 1*G 2)) :=
      anti_three _ _ _ _ (hg 0 3 (by decide)) (hg 1 3 (by decide)) (hg 2 3 (by decide))
    rw [E,neg_mul,mul_neg,neg_neg,
      prefix_anti_alt _ _ (anti_three _ _ _ _ (hg 0 3 (by decide))
        (hg 1 3 (by decide)) (hg 2 3 (by decide))),neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact pairing including multiplicities, for every amplitude of the
same law whose mass-square was given on a genuine open patch. -/
def actual_opposite_first_order_eigenspaces (G : Fin 4→Module.End ℝ E)
    (O : Set Amp) (HO : IsOpen O) (HN : O.Nonempty)
    (H : ∀ r∈O,(firstOrderMass G r)^2=(amplitudeSq r) • (1:Module.End ℝ E))
    (r : Amp) (m : ℝ) :
    Module.End.eigenspace (firstOrderMass G r) m ≃ₗ[ℝ]
      Module.End.eigenspace (firstOrderMass G r) (-m) := by
  obtain ⟨G2,GA⟩ := actual_open_mass_forces_anticommutator G O HO HN H
  let V := cliffordVolume G
  let A := firstOrderMass G r
  have K : V*A=-(A*V) := by
    change V*(∑ i,r i • G i)= -((∑ i,r i • G i)*V)
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _=>?_
    have K : V*G i=-(G i*V) := cliffordVolume_anticommute G GA i
    rw [mul_smul_comm,smul_mul_assoc,K,smul_neg]
  have Vbij : Function.Bijective V := by
    have f (i : Fin 4) : Function.Involutive (G i) := by
      intro e
      have Z := congrArg (fun T : Module.End ℝ E=>T e) (G2 i)
      exact Z
    exact ((f 0).bijective.comp (f 1).bijective).comp (f 2).bijective |>.comp (f 3).bijective
  have ant (v : E) : A (V v)=-(V (A v)) := by
    have e := congrArg (fun T : Module.End ℝ E=>T v) K
    change V (A v)=-(A (V v)) at e
    rw [e,neg_neg]
  let F : Module.End.eigenspace A m →ₗ[ℝ] Module.End.eigenspace A (-m) :=
    { toFun := fun e=>⟨V e,by
        have HE := Module.End.mem_eigenspace_iff.mp e.property
        apply Module.End.mem_eigenspace_iff.mpr
        rw [ant,HE,map_smul,neg_smul]⟩
      map_add' := fun x y=>Subtype.ext (V.map_add x y)
      map_smul' := fun r x=>Subtype.ext (V.map_smul r x) }
  apply LinearEquiv.ofBijective F
  constructor
  · intro x y h
    apply Subtype.ext
    exact Vbij.1 (congrArg Subtype.val h)
  · intro y
    obtain ⟨v,hv⟩ := Vbij.2 (y:E)
    have Y := Module.End.mem_eigenspace_iff.mp y.property
    have J : A v=m • v := by
      apply Vbij.1
      rw [map_smul,hv]
      have E := ant v
      rw [hv,Y,neg_smul] at E
      exact (neg_injective E).symm
    exact ⟨⟨v,Module.End.mem_eigenspace_iff.mpr J⟩,Subtype.ext hv⟩

#print axioms actual_opposite_first_order_eigenspaces
end SAQG.Quantum.Section05
