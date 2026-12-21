import Causal.OpenBoundary
import Mathlib.Tactic

/-! §12.1’s actual Eq–N cone-hinge from r_E₁=(0,R,0,0),
r_U=(0,0,0,R), old tip=(p,0,0,0), v=(v₀,bₓ,bᵧ,b_z).
The nondegenerate open-boundary angle condition is demonstrated on
a strict, explicit Lorentzian neighborhood, not just postulated. -/
namespace SAQG.Causal
noncomputable section

def northHingeSq (p R lam v0 bx bz : ℝ) : ℝ × ℝ × ℝ :=
  (p^2+R^2-lam*(-p*v0+R*bz)^2,
   p^2+R^2-lam*(-p*v0+R*bx)^2,
   2*R^2-lam*(R*(bz-bx))^2)

theorem north_hinge_det_tilt (p R lam v0 bx byy bz : ℝ)
    (norm : v0^2+bx^2+byy^2+bz^2=1) :
    let ℓ := northHingeSq p R lam v0 bx bz
    triangleDiscriminant ℓ.1 ℓ.2.1 ℓ.2.2/4 =
      R^2*(2*p^2+R^2)*(1-lam*(1-byy^2)) +
        lam*R^2*(R*v0+p*(bx+bz))^2 := by
  dsimp [northHingeSq]
  unfold triangleDiscriminant
  have hu : 1-byy^2=v0^2+bx^2+bz^2 := by linarith
  rw [hu]
  ring

theorem north_hinge_shell_edge_tilt (p R lam v0 bx byy bz : ℝ)
    (norm : v0^2+bx^2+byy^2+bz^2=1) :
    (northHingeSq p R lam v0 bx bz).2.2 =
      R^2*(2*(1-lam*(1-byy^2))+lam*(2*v0^2+(bx+bz)^2)) := by
  unfold northHingeSq
  dsimp
  have hu : 1-byy^2=v0^2+bx^2+bz^2 := by linarith
  rw [hu]
  ring

/-- In particular this proves strict hinge and fixed shell-edge margins for
every p and λ on the stated explicit subset of the tilted shell branch. -/
theorem north_hinge_strict_margins (p R lam v0 bx byy bz : ℝ)
    (Rpos : 0<R) (lamPos : 0≤lam)
    (norm : v0^2+bx^2+byy^2+bz^2=1) (ml : lam*(1-byy^2)<1) :
    let ℓ := northHingeSq p R lam v0 bx bz
    0 < ℓ.2.2 ∧ 0 < triangleDiscriminant ℓ.1 ℓ.2.1 ℓ.2.2 := by
  dsimp only
  have m : 0<1-lam*(1-byy^2) := sub_pos.mpr ml
  constructor
  · rw [north_hinge_shell_edge_tilt p R lam v0 bx byy bz norm]
    positivity
  · have eq := north_hinge_det_tilt p R lam v0 bx byy bz norm
    dsimp only at eq
    have eq' : 0 < triangleDiscriminant (northHingeSq p R lam v0 bx bz).1
        (northHingeSq p R lam v0 bx bz).2.1 (northHingeSq p R lam v0 bx bz).2.2 / 4 := by
      rw [eq]
      positivity
    linarith

theorem north_hinge_margin_compatible_spacelike_tip (lam v0 bx byy bz : ℝ)
    (lamPos : 0≤lam) (norm : v0^2+bx^2+byy^2+bz^2=1) (ml : lam*(1-byy^2)<1) :
    0 < 1-lam*v0^2 := by
  have hv : v0^2 ≤ 1-byy^2 := by nlinarith [sq_nonneg bx, sq_nonneg bz]
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hv lamPos).trans_lt ml)

/-- A nonzero transverse component guarantees a nonempty Lorentzian
interval meeting these strict cone margins and the spacelike-tip bound. -/
theorem north_hinge_lorentz_interval (v0 bx byy bz : ℝ)
    (norm : v0^2+bx^2+byy^2+bz^2=1) (hy : byy≠0) :
    ∃ lam : ℝ, 1<lam ∧ lam*(1-byy^2)<1 ∧ 0<1-lam*v0^2 := by
  have y : 0<byy^2 := sq_pos_of_ne_zero hy
  let lam := 1+byy^2/2
  have ll : 1<lam := by dsimp [lam]; linarith
  have mm : lam*(1-byy^2)<1 := by
    dsimp [lam]
    nlinarith [sq_nonneg (byy^2)]
  exact ⟨lam,ll,mm,north_hinge_margin_compatible_spacelike_tip lam v0 bx byy bz
    (by linarith) norm mm⟩


/-- Realization of OpenBoundary's nonzero diagonal witness whenever W is
the developed Minkowski embedding of the stated old cone hinge. -/
theorem DevelopedWedge.oldNorth_anchor_nonzero_of_tilt (W : DevelopedWedge)
    (p R lam v0 bx byy bz c k : ℝ)
    (Rpos : 0<R) (lamPos : 0≤lam)
    (norm : v0^2+bx^2+byy^2+bz^2=1) (ml : lam*(1-byy^2)<1)
    (hc : c≠0) (hk : k≠0)
    (edgeU : (W.projLength .U)^2+(W.xColumn .U)^2=(northHingeSq p R lam v0 bx bz).1)
    (edgeE : (W.projLength .E₁)^2+(W.xColumn .E₁)^2=(northHingeSq p R lam v0 bx bz).2.1)
    (edgeShell : W.shellSq .U .E₁=(northHingeSq p R lam v0 bx bz).2.2) :
    deriv (fun t => deriv (fun s => c*k*W.oldNorthArea DevelopedWedge.oldNorthPoleShift s) t) 0 ≠ 0 := by
  have hh := north_hinge_strict_margins p R lam v0 bx byy bz Rpos lamPos norm ml
  apply W.oldNorth_anchor_nonzero hc hk
  · rw [edgeShell]
    exact hh.1
  · rw [edgeU,edgeE,edgeShell]
    exact hh.2

#print axioms north_hinge_strict_margins
#print axioms north_hinge_lorentz_interval
#print axioms DevelopedWedge.oldNorth_anchor_nonzero_of_tilt
end
end SAQG.Causal

