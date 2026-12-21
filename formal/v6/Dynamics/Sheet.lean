import Foundation.Microgeometry

namespace SAQG.Full.Dynamics
open Std Lean.Grind SAQG.Foundation

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The same cut point carries naked q, WZW current Gram, an induced loaded ADM
Gram, and tension. Volume roots are records of the positive Lorentzian branch,
not independent source parameters. All entries refer to the same cut. -/
structure SheetPoint (K : Type u) [Field K] [LE K] [LT K] where
  sheet : SheetMetric K
  shell : ShellScalars K
  sameLoaded : sheet.loaded = shell.metric
  tension : K
  tension_pos : 0 < tension
  qVol : K
  qVol_pos : 0 < qVol
  qVol_sq : qVol^2 = -sheet.q.det
  tangentLength : K
  tangent_pos : 0 < tangentLength
  tangent_sq : tangentLength^2 = shell.zz
  speedRoot : K
  speed_pos : 0 < speedRoot
  speed_sq : speedRoot^2 = shell.lapse^2-shell.transverseNormSq shell.zz⁻¹
  lapse_pos : 0 < shell.lapse

def SheetPoint.vol (p : SheetPoint K) : K := p.tangentLength*p.speedRoot
def SheetPoint.action (p : SheetPoint K) : K := -p.tension*p.vol
def SheetPoint.uPerp (p : SheetPoint K) : K := p.shell.transverseNormSq p.shell.zz⁻¹
def SheetPoint.coeff (p : SheetPoint K) : K := p.tension*p.tangentLength / p.speedRoot
def SheetPoint.energy (p : SheetPoint K) : K := p.shell.lapse*p.coeff
def SheetPoint.pNormSq (p : SheetPoint K) : K := p.coeff^2*p.uPerp

omit [LawfulOrderLT K] in
theorem SheetPoint.vol_pos (p : SheetPoint K) : 0 < p.vol :=
  OrderedRing.mul_pos p.tangent_pos p.speed_pos

private theorem SheetPoint.zz_ne (p : SheetPoint K) : p.shell.zz ≠ 0 := by
  have h := OrderedRing.mul_pos p.tangent_pos p.tangent_pos
  exact Preorder.ne_of_gt (show 0 < p.shell.zz by grind [p.tangent_sq])

/-- ADM root equals the actual volume root of the loaded sheet. The step from
q+κJ to the action no longer treats the determinants as unrelated numbers. -/
theorem SheetPoint.vol_sq (p : SheetPoint K) : p.vol^2 = -p.sheet.loaded.det := by
  rw [p.sameLoaded, ShellScalars.gram_split _ _ (Field.mul_inv_cancel p.zz_ne)]
  unfold vol
  have a := p.tangent_sq
  have b := p.speed_sq
  grind

/-- The kinetic coefficient contracts with the actual transverse tangent,
so the reparametrization constraint follows from projection. -/
theorem SheetPoint.tangent_constraint (p : SheetPoint K) :
    p.coeff*(p.shell.vz-(p.shell.vz*p.shell.zz⁻¹)*p.shell.zz)=0 := by
  rw [ShellScalars.transverse_eval _ _ (Field.mul_inv_cancel p.zz_ne), Semiring.mul_zero]

theorem SheetPoint.future_energy (p : SheetPoint K) : 0 < p.energy := by
  unfold energy coeff
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos p.lapse_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos p.tension_pos p.tangent_pos) (Field.IsOrdered.inv_pos_iff.mpr p.speed_pos))

theorem SheetPoint.energy_shell (p : SheetPoint K) :
    p.energy^2 = p.pNormSq+p.tension^2*p.shell.zz := by
  have hD := Field.inv_mul_cancel (Preorder.ne_of_gt p.speed_pos)
  have hZ := p.tangent_sq
  have hB := p.speed_sq
  simp only [energy,coeff,pNormSq,uPerp,Field.div_eq_mul_inv]
  grind

theorem SheetPoint.legendre (p : SheetPoint K) :
    p.coeff*p.uPerp-p.action = p.shell.lapse*p.energy := by
  have hi := Field.inv_mul_cancel (Preorder.ne_of_gt p.speed_pos)
  have hB := p.speed_sq
  simp only [coeff, uPerp, action, vol, energy, Field.div_eq_mul_inv]
  grind

theorem SheetPoint.inverse_momentum (p : SheetPoint K) (v : K) :
    p.shell.lapse*(p.coeff*v)/p.energy = v := by
  have hi := Field.inv_mul_cancel (Preorder.ne_of_gt p.future_energy)
  unfold energy at hi
  rw [Field.div_eq_mul_inv]
  unfold energy
  grind

/-- Symmetric metric perturbation. The compact current is fixed. -/
def perturb (g h : Sym2 K) (d : K) : Sym2 K :=
  ⟨g.tt+d*h.tt,g.ts+d*h.ts,g.ss+d*h.ss⟩
def cofContract (g h : Sym2 K) : K := g.ss*h.tt-2*g.ts*h.ts+g.tt*h.ss

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem det_perturb (g h : Sym2 K) (d : K) :
    (perturb g h d).det = g.det+d*cofContract g h+d^2*h.det := by
  simp only [perturb, cofContract, Sym2.det]
  grind

def SheetPoint.stressFactor (p : SheetPoint K) : K :=
  p.tension/(p.qVol*p.vol)

/-- Contravariant sheet stress: -T vΓ Γ⁻¹/vq, rewritten using detΓ=-vΓ².
This is subsequently paired with a covariant perturbation or pushed forward. -/
def SheetPoint.stress (p : SheetPoint K) : Sym2 K :=
  let a := p.stressFactor
  let g := p.sheet.loaded
  ⟨a*g.ss,-a*g.ts,a*g.tt⟩

def contract (t h : Sym2 K) : K := t.tt*h.tt+2*t.ts*h.ts+t.ss*h.ss

/-- Exact regular-branch variation, including the finite off-linear term.
The numerator and root conditions are built from the same loaded metric. -/
theorem SheetPoint.stress_secant (p : SheetPoint K) (h : Sym2 K) (d w : K)
    (hd : d ≠ 0) (hw : 0 < w) (hw2 : w^2 = -(perturb p.sheet.loaded h d).det) :
    (-p.tension*w-p.action)/d =
    p.tension*(cofContract p.sheet.loaded h+d*h.det)/(w+p.vol) := by
  have hv := p.vol_sq
  have hi := Field.inv_mul_cancel hd
  have hn : 0 < w+p.vol := by
    have := p.vol_pos
    grind
  have hx := Field.inv_mul_cancel (Preorder.ne_of_gt hn)
  rw [det_perturb] at hw2
  simp only [action, Field.div_eq_mul_inv]
  grind

/-- Twice the linear coefficient of action variation is the volume-weighted
stress contraction. The continuum derivative additionally uses continuity of
the positive root and admissible variations of the embedding. -/
theorem SheetPoint.stress_coefficient (p : SheetPoint K) (h : Sym2 K) :
    p.qVol*contract p.stress h = p.tension*cofContract p.sheet.loaded h / p.vol := by
  have h1 := Field.inv_mul_cancel (Preorder.ne_of_gt p.qVol_pos)
  simp only [contract, stress, stressFactor, cofContract, Field.div_eq_mul_inv, Field.inv_mul]
  grind

/-- Multiplying the determinant of t^{ab} by detq gives det(t^a_b)=T². -/
theorem SheetPoint.mixed_det (p : SheetPoint K) :
    p.stress.det*p.sheet.q.det = p.tension^2 := by
  have hq := p.qVol_sq
  have hv := p.vol_sq
  have iq := Field.inv_mul_cancel (Preorder.ne_of_gt p.qVol_pos)
  have iv := Field.inv_mul_cancel (Preorder.ne_of_gt p.vol_pos)
  have fac : p.stress.det = p.stressFactor^2*p.sheet.loaded.det := by
    simp only [stress,Sym2.det]
    grind
  rw [fac]
  simp only [stressFactor,Field.div_eq_mul_inv,Field.inv_mul]
  grind

/-- A loaded characteristic carried by the compact Gram projects inside or on
the physical cone under the sign hypothesis on the WZW kinetic metric. -/
theorem SheetPoint.physical_cone (p : SheetPoint K) (r : PlaneVector K)
    (hnull : p.shell.metric.eval r = 0) (hk : 0 ≤ p.sheet.kappa)
    (hg : 0 ≤ p.sheet.compactGram.eval r) : p.sheet.q.eval r ≤ 0 := by
  rw [← p.sameLoaded] at hnull
  rw [p.sheet.projected_characteristic r hnull]
  have := OrderedRing.mul_nonneg hk hg
  grind

end SAQG.Full.Dynamics

#print axioms SAQG.Full.Dynamics.SheetPoint.stress_secant
#print axioms SAQG.Full.Dynamics.SheetPoint.mixed_det
#print axioms SAQG.Full.Dynamics.SheetPoint.legendre
#print axioms SAQG.Full.Dynamics.SheetPoint.physical_cone
