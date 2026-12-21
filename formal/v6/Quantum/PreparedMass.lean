import Quantum.DynamicsBridge
import Quantum.Junction
import Mathlib.LinearAlgebra.Matrix.Kronecker
 
/-! Operands of this mass law are records of a single common preparation.
The three signed controls are independent; squared station settings in
the manuscript do not discard the signed matrix before the determinant. -/

open scoped BigOperators Matrix Kronecker
open Matrix
namespace SAQG.Quantum

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

structure PreparedMass (ι : Type u) [Fintype ι] (G Guide Record : Type u) where
  preparation : SAQG.Foundation.Preparation ℝ G Guide Record (Matrix ι ι ℝ)
  positive : preparation.support.PosDef
  contact : ι → ℝ
  normalized : ∑ i, (contact i)^2 = 1
  rx : ℝ
  ra : ℝ
  rb : ℝ
  hx : preparation.loads.x = rx*rx
  ha : preparation.loads.a = ra*ra
  hb : preparation.loads.b = rb*rb

noncomputable def PreparedMass.port {G Guide Record : Type u}
    (P : PreparedMass ι G Guide Record) : SpectralPort ι :=
  SpectralPort.fromSupport P.preparation.support P.positive P.contact P.normalized

noncomputable def PreparedMass.channelMatrix {G Guide Record : Type u}
    (P : PreparedMass ι G Guide Record) (c : LoadChannel) : Matrix (ι × Copy) (ι × Copy) ℝ :=
  tensorMass P.preparation.support P.contact P.rx
    (boolScalar c.A*P.ra) (boolScalar c.B*P.rb)

theorem PreparedMass.load_matches {G Guide Record : Type u}
    (P : PreparedMass ι G Guide Record) (c : LoadChannel) :
    signedNormSq P.rx (boolScalar c.A*P.ra) (boolScalar c.B*P.rb) =
      channelSquaredLoad P.preparation.loads c := by
  unfold signedNormSq
  simp only [pow_two]
  exact signedMassLoad_matches _ _ _ _ P.hx P.ha P.hb c

theorem PreparedMass.channel_spectral {G Guide Record : Type u}
    (P : PreparedMass ι G Guide Record) (c : LoadChannel) :
    let U : Matrix ι ι ℝ := P.positive.isHermitian.eigenvectorUnitary
    (Uᵀ ⊗ₖ (1 : Matrix Copy Copy ℝ)) * P.channelMatrix c * (U ⊗ₖ 1) =
      massAt P.port.mass P.port.column P.rx (boolScalar c.A*P.ra) (boolScalar c.B*P.rb) 0 :=
  measured_support_mass_in_frame P.preparation.support P.positive P.contact P.normalized
    P.rx (boolScalar c.A*P.ra) (boolScalar c.B*P.rb)

theorem unloaded_square_positive_det (s : SpectralPort ι) (k : ℝ) :
    (freeAt (fun i => (s.mass i : ℂ)) 0 ^ 2 + ((k^2 : ℝ) : ℂ) • 1).det ≠ 0 := by
  classical
  have h : (freeAt (fun i => (s.mass i : ℂ)) 0 ^ 2 + ((k^2 : ℝ) : ℂ) • 1) =
      Matrix.diagonal (fun p : ι×Copy => ((s.mass p.1^2 + k^2 : ℝ) : ℂ)) := by
    rw [freeAt,pow_two,Matrix.diagonal_mul_diagonal]
    ext ⟨i,c⟩ ⟨j,d⟩
    by_cases h : (i,c) = (j,d)
    · cases h
      cases c <;> simp [grading, Matrix.one_apply, Matrix.diagonal_apply, pow_two]
    · simp [h, Matrix.one_apply, Matrix.diagonal_apply]
  rw [h,Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  exact_mod_cast (show 0 < s.mass p.1^2+k^2 by have := s.positive p.1; positivity).ne'

theorem PreparedMass.channel_determinant {G Guide Record : Type u}
    (P : PreparedMass ι G Guide Record) (c : LoadChannel) (k : ℝ) :
    let h := fun i => (P.port.mass i : ℂ)
    let e := fun i => (P.port.column i : ℂ)
    let D := massAt h e (P.rx:ℂ) ((boolScalar c.A*P.ra : ℝ):ℂ)
        ((boolScalar c.B*P.rb : ℝ):ℂ) 0
    (D^2 + ((k^2 : ℝ) : ℂ) • 1).det /
      (freeAt h 0 ^ 2 + ((k^2 : ℝ) : ℂ) • 1).det =
      ((1+channelSquaredLoad P.preparation.loads c*P.port.T (k^2):ℝ):ℂ)^8 := by
  dsimp only
  rw [finite_support_physical_det P.port, P.load_matches]
  apply mul_div_cancel_left₀
  exact unloaded_square_positive_det P.port k

end SAQG.Quantum
