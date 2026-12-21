import Dynamics.OrderedChiralVertex

/-! The full source §18.11 conjugation also acts on the momentum of
the moving actuator. Exact formula on differentiable matrix-valued
amplitudes along a real coordinate of Y; columns are applied separately.
No self-adjoint closure of an unbounded operator is asserted here. -/
noncomputable section
namespace SAQG.Full.Dynamics
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 750000
variable {ν : Type*} [Fintype ν] [DecidableEq ν]
local notation "A" => Matrix ν ν ℂ

def actualCanonicalMountMomentum (ψ : ℝ→A) (q : ℝ) : A :=
  (-Complex.I) • deriv ψ q

theorem actual_covariant_mount_momentum_on_test_amplitudes
    (U ψ : ℝ→A) (q : ℝ) (U' ψ' : A)
    (hU : HasDerivAt U U' q) (hψ : HasDerivAt ψ ψ' q)
    (hu : ∀ s, U s*star (U s)=1) :
    U q*actualCanonicalMountMomentum (fun s => star (U s)*ψ s) q =
      actualCanonicalMountMomentum ψ q+(Complex.I • (U'*star (U q)))*ψ q := by
  have hProd := hU.fun_mul hU.star
  have hConst : HasDerivAt (fun s => U s*star (U s)) (0:A) q := by
    simp only [hu]
    exact hasDerivAt_const q _
  have hanti : U'*star (U q)+U q*star U'=0 := hProd.unique hConst
  have hneg : U q*star U'=-(U'*star (U q)) := by
    calc
      _ = (U'*star (U q)+U q*star U')-(U'*star (U q)) := by abel
      _ = _ := by rw [hanti,zero_sub]
  have hAct := hU.star.fun_mul hψ
  unfold actualCanonicalMountMomentum
  rw [hAct.deriv,hψ.deriv]
  rw [Matrix.mul_smul,Matrix.mul_add,←Matrix.mul_assoc (U q) (star U') (ψ q),
    ←Matrix.mul_assoc (U q) (star (U q)) ψ',hu,hneg,Matrix.one_mul,Matrix.neg_mul,
    smul_add,smul_neg,neg_smul,neg_neg,Matrix.smul_mul]
  exact add_comm _ _

theorem actual_covariant_mount_momentum_for_generator
    (G ψ : ℝ→A) (ε q : ℝ) (U' ψ' : A)
    (hG : ∀ s, star (G s)=G s)
    (hU : HasDerivAt (fun s => NormedSpace.exp (ε • (Complex.I • G s))) U' q)
    (hψ : HasDerivAt ψ ψ' q) :
    let U := fun s => NormedSpace.exp (ε • (Complex.I • G s))
    U q*actualCanonicalMountMomentum (fun s => star (U s)*ψ s) q =
      actualCanonicalMountMomentum ψ q+(Complex.I • (U'*star (U q)))*ψ q := by
  intro U
  apply actual_covariant_mount_momentum_on_test_amplitudes U ψ q U' ψ' hU hψ
  intro s
  have hsk : star (Complex.I • G s) = -(Complex.I • G s) := by
    simp only [star_smul,hG,Complex.star_def,Complex.conj_I,neg_smul]
  exact (Unitary.mem_iff.mp (signed_vertex_unity (Complex.I • G s) hsk ε)).2

#print axioms actual_covariant_mount_momentum_on_test_amplitudes
#print axioms actual_covariant_mount_momentum_for_generator
end SAQG.Full.Dynamics
