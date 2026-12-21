import Dynamics.RingDuhamel

/-! What a moving physical square-root branch would have to satisfy
in a genuinely noncommuting loaded support. No differentiable
eigenbasis or scalar shift of each eigenvalue is assumed. The square
root's matrix derivative is an explicit local premise here, not a
derivation of an additional oscillator transition weight. -/
noncomputable section
open Filter Matrix SAQG.Quantum
open scoped Matrix Matrix.Norms.L2Operator Topology
namespace SAQG.Full.Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem loadedSquaredMass_hasDerivAt (S : SpectralPort ι) (c : ℝ) :
    HasDerivAt (loadedSquaredMass S)
      (vecMulVec (spectralColumn S) (spectralColumn S)) c := by
  let V := vecMulVec (spectralColumn S) (spectralColumn S)
  let B := diagonal (fun i => S.mass i^2)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have H : Tendsto (fun _ : ℝ => V) (𝓝[≠] (0:ℝ)) (𝓝 V) := tendsto_const_nhds
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  change V = h⁻¹ • ((B+(c+h) • V)-(B+c • V))
  rw [show B+(c+h) • V-(B+c • V)=h • V by rw [add_smul]; abel,
    smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem loadedSquareRoot_derivative_sylvester (S : SpectralPort ι) (c : ℝ)
    (B : ℝ → Matrix ι ι ℝ) (X : Matrix ι ι ℝ)
    (hb : ∀ᶠ u in 𝓝 c, B u*B u = loadedSquaredMass S u)
    (hB : HasDerivAt B X c) :
    X*B c+B c*X = vecMulVec (spectralColumn S) (spectralColumn S) := by
  have h : HasDerivAt (fun u => B u*B u) (X*B c+B c*X) c := hB.mul hB
  have hh : HasDerivAt (loadedSquaredMass S) (X*B c+B c*X) c :=
    h.congr_of_eventuallyEq (hb.mono (fun _ hx => hx.symm))
  exact hh.unique (loadedSquaredMass_hasDerivAt S c)

theorem positiveDiagonal_sylvester_entry (m v : ι → ℝ) (X : Matrix ι ι ℝ)
    (hm : ∀ i, 0 < m i)
    (h : X*diagonal m+diagonal m*X = vecMulVec v v) (i j : ι) :
    X i j = v i*v j/(m i+m j) := by
  have H := congrArg (fun Q : Matrix ι ι ℝ => Q i j) h
  change (X*diagonal m+diagonal m*X) i j = vecMulVec v v i j at H
  rw [Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.vecMulVec_apply] at H
  apply (eq_div_iff (add_pos (hm i) (hm j)).ne').2
  linarith only [H,show X i j*(m i+m j)=X i j*m j+m i*X i j by ring]

#print axioms loadedSquareRoot_derivative_sylvester
#print axioms positiveDiagonal_sylvester_entry
end SAQG.Full.Dynamics
