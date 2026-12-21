import Quantum.Section05IsolatedInertia

/-! §5.6 endpoints for the same actual signed-octet result: the native
matrix derivative and actual orthonormal frame, the unsquared load
coordinate, and the strict frequency readout at fixed other works. -/
noncomputable section
open Matrix Filter Set
open scoped Matrix Topology
namespace SAQG.Quantum.Section05
open SAQG.Quantum.RotatingLocalMass

theorem actual_isolated_signed_dot_entry (m a b x : ℝ) (i j : Copy) (hx : 0<x) :
    HasDerivAt (fun u=>isolatedSignedMass m a b u i j) (isolatedSignedDot x i j) x := by
  have H := (((Real.hasDerivAt_sqrt hx.ne').mul_const (Gr 1 0 0 i j)).const_add
    (m*G0 i j+Gr 0 a b i j))
  convert H using 1
  · funext u
    unfold isolatedSignedMass
    rw [Gr_affine]
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  · rfl

theorem actual_isolated_signed_eigenframe (m a b x : ℝ) :
    ∃ (U : OctMat) (d : Copy→ℝ),Uᵀ*U=1 ∧ U*Uᵀ=1 ∧
      Uᵀ*isolatedSignedMass m a b x*U=diagonal d := by
  have HG : (G0:OctMat).IsHermitian := by
    ext i j
    by_cases E : i=j
    · subst j; simp [G0]
    · simp [G0,Matrix.conjTranspose_apply,E,Ne.symm E]
  have HR : (Gr (Real.sqrt x) a b).IsHermitian := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [Gr,qblock,Matrix.conjTranspose_apply]
  have HD : (isolatedSignedMass m a b x).IsHermitian := by
    unfold isolatedSignedMass
    exact (HG.smul (IsSelfAdjoint.all m)).add HR
  let U : OctMat := HD.eigenvectorUnitary
  refine ⟨U,HD.eigenvalues,?_,?_,?_⟩
  · rw [transpose_star_real]
    exact Unitary.coe_star_mul_self _
  · rw [transpose_star_real]
    exact Unitary.coe_mul_star_self _
  · rw [transpose_star_real]
    simpa [Unitary.conjStarAlgAut_apply] using HD.conjStarAlgAut_star_eigenvectorUnitary

def rigidSignedInertiaExpr (hbar z x : ℝ) : ℝ :=
  hbar/(96*Real.pi*z^2)+hbar/(32*Real.pi*z)*(1/x-1/z)

theorem actual_signed_inertia_unsquared_limit (hbar y : ℝ) (hy : 0<y) :
    Tendsto (fun x=>4*x*rigidSignedInertiaExpr hbar (y+x) x) (𝓝[>] 0)
      (𝓝 (hbar/(8*Real.pi*y))) := by
  let B : ℝ→ℝ := fun x=>hbar/(8*Real.pi*(y+x))-hbar*x/(12*Real.pi*(y+x)^2)
  have H : ContinuousAt B 0 := by
    unfold B
    fun_prop (disch := norm_num [hy.ne',Real.pi_ne_zero])
  have E : B 0=hbar/(8*Real.pi*y) := by simp [B]
  refine ((E ▸ H.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0<x := hx
  have z : 0<y+x := by linarith
  unfold B rigidSignedInertiaExpr
  field_simp [z.ne',hx'.ne',Real.pi_ne_zero]
  ring

theorem actual_isolated_inertia_lowers_frequency (hbar z x R K : ℝ)
    (hh : 0<hbar) (hx : 0<x) (hz : x<z) (hR : 0<R) (hK : 0≤K) :
    0<hbar/(32*Real.pi*z)*(1/x-1/z) ∧
      Real.sqrt (R/(K+rigidSignedInertiaExpr hbar z x)) <
        Real.sqrt (R/(K+hbar/(96*Real.pi*z^2))) := by
  have hz' : 0<z := hx.trans hz
  have H : 0<hbar/(32*Real.pi*z)*(1/x-1/z) := by
    apply mul_pos (by positivity)
    rw [one_div,one_div]
    exact sub_pos.mpr (inv_strictAnti₀ hx hz)
  have J : 0<K+hbar/(96*Real.pi*z^2) := by
    exact add_pos_of_nonneg_of_pos hK (by positivity)
  refine ⟨H,?_⟩
  apply Real.sqrt_lt_sqrt (by unfold rigidSignedInertiaExpr; exact div_nonneg hR.le (by linarith))
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ J (by unfold rigidSignedInertiaExpr; linarith)) hR

#print axioms actual_isolated_signed_dot_entry
#print axioms actual_isolated_signed_eigenframe
#print axioms actual_signed_inertia_unsquared_limit
#print axioms actual_isolated_inertia_lowers_frequency
end SAQG.Quantum.Section05
