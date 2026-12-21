import Gravity.ReggeChain

/-! §9 lift:measure; moving area carriers, product screen and gravitational
clock measurements, lines 7386–7857 of the pinned theory long manuscript.
Metric computations are jet-wise in the declared coordinates; integrated
relations consume explicitly named linear test operations. -/
namespace SAQG.Sections.Gravity
open Lean.Grind SAQG.Gravity
set_option linter.unusedSectionVars false

section Screen
variable {K : Type} [Field K]

/-- Pointwise reads of a single coplanar family; b is drift and c the half-width
of projected slopes. The stress uses the paper's ordinary orthonormal frame. -/
theorem stress_determinant (r b c τ : K) (flux : r*c=τ) :
    (r*b)^2-r*(r*(b*b-c*c))=τ^2 := by grind

/-- Source calibration from measured screen and null readings after subtracting
the trial coupling's other stress. Multiply back by the actual calibrated
factor to avoid division and preserve signs. -/
theorem attributable_strength (P : SampledHistory (K:=K))
    (det half : K) (hhalf : 2*half=1) (ρ j p kr lp lm : K)
    (materialDet : j^2 - ρ*p=det^2)
    (trans : (4*P.F)*kr=ρ-p)
    (plus : (4*P.F)*lp=ρ+p-2*j)
    (minus : (4*P.F)*lm=ρ+p+2*j) :
    (2*P.F)^2*(kr^2-lp*lm)=det^2 := by
  have h₁ := congrArg (fun u : K => u*u) trans
  have h₂ : ((4*P.F)*lp)*((4*P.F)*lm)=(ρ+p-2*j)*(ρ+p+2*j) := by rw [plus,minus]
  have four : (4:K)*(half*half)=1 := by grind
  have hd : (4:K)*((2*P.F)^2*(kr^2-lp*lm))=4*det^2 := by grind
  have h := congrArg (fun u : K => (half*half)*u) hd
  grind

/-- The axial product Einstein block, separately from its material source. In
a flat axial plane times a two-dimensional screen the independent screen
Ricci tensor is K h, so the scalar trace is 2K. The concrete result records
the two coefficient blocks of G, independent of stress. -/
theorem product_einstein_blocks (κ scalar : K) (curvatureTrace : scalar=κ+κ)
    (half : K) (halfLaw : 2*half=1) :
    0-half*scalar= -κ ∧ κ-half*scalar=0 := by grind

/-- Do not confuse the count of independent line fields with the number of
hinges. d_i are core integrals of Gaussian curvature with normalized ν_i. -/
theorem product_deficits (P : SampledHistory (K:=K)) (π M J : K)
    {I : Type} (xs : List I) (δ r : I → K) (hg : (2*P.F)*(2*π)=M*J)
    (fieldEqCore : ∀ i, (2*P.F)*δ i = J*r i)
    (gaussBonnet : tot xs δ=4*π) (hJ : J≠0) :
    (∀ i, M*δ i=2*π*r i) ∧ tot xs r=2*M := by
  have hi := Field.mul_inv_cancel hJ
  have c (i : I) : M*δ i=2*π*r i := by
    have q := fieldEqCore i
    have h : (M*δ i)*J=(2*π*r i)*J := by grind
    have hp := congrArg (fun x : K => x*J⁻¹) h
    grind
  have all := tot_ext xs (fun i => (2*P.F)*δ i) (fun i => J*r i) fieldEqCore
  rw [tot_smul,tot_smul,gaussBonnet] at all
  have total : J*tot xs r=J*(2*M) := by grind
  have total' := congrArg (fun x : K => x*J⁻¹) total
  exact ⟨c,by grind⟩
end Screen

section Warp
variable {K : Type} [Field K]

abbrev Jet4 (K : Type) := Fin 4 → Fin 4 → Fin 4 → K
def sum4 (x : Fin 4 → K) : K := x 0+x 1+x 2+x 3

structure WarpPoint where
  half : K
  hh : 2*half=1
  A : K
  invA : K
  invertible : A*invA=1
  dA : K
  ddA : K
  H : K
  dHu : K
  dHx : K
  dHy : K
  lapH : K

/-- Normal coordinates on the positive quiet screen at one event. Axial
coordinate order is (u,r,x,y). The connection below is independently validated
against the inverse metric and its first derivative using the Christoffel
formula, rather than guessed from the pulse equation. -/
def WarpPoint.metric (p : WarpPoint (K:=K)) (i j : Fin 4) : K :=
  if i=0 ∧ j=0 then p.H else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -1
  else if i=j ∧ i.val≥2 then p.A*p.A else 0
def WarpPoint.inverse (p : WarpPoint (K:=K)) (i j : Fin 4) : K :=
  if i=1 ∧ j=1 then -p.H else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then -1
  else if i=j ∧ i.val≥2 then p.invA*p.invA else 0
def WarpPoint.dmetric (p : WarpPoint (K:=K)) (d i j : Fin 4) : K :=
  if i=0 ∧ j=0 then if d=0 then p.dHu else if d=2 then p.dHx else if d=3 then p.dHy else 0
  else if i=j ∧ i.val≥2 ∧ d=0 then 2*p.A*p.dA else 0

def christoffel (p : WarpPoint (K:=K)) (k i j : Fin 4) : K :=
  p.half*sum4 (fun l => p.inverse k l*(p.dmetric i l j+p.dmetric j l i-p.dmetric l i j))

def WarpPoint.conn (p : WarpPoint (K:=K)) (k i j : Fin 4) : K :=
  if k=1 then
    if i=0 ∧ j=0 then -p.half*p.dHu
    else if (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) then -p.half*p.dHx
    else if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then -p.half*p.dHy
    else if i=j ∧ i.val≥2 then p.A*p.dA else 0
  else if k.val≥2 then
    if i=0 ∧ j=0 then
      -p.half*(p.invA*p.invA)*(if k=2 then p.dHx else p.dHy)
    else if (i=0 ∧ j=k) ∨ (i=k ∧ j=0) then p.dA*p.invA else 0
  else 0

set_option maxHeartbeats 1200000 in
theorem warp_metric_inverse (p : WarpPoint (K:=K)) (i j : Fin 4) :
    sum4 (fun k => p.metric i k*p.inverse k j)=(if i=j then 1 else 0) := by
  have hi := p.invertible
  rcases i with ⟨_ | _ | _ | _ | n, hi⟩ <;> try omega
  all_goals rcases j with ⟨_ | _ | _ | _ | m, hj⟩ <;> try omega
  all_goals
    (simp [WarpPoint.metric,WarpPoint.inverse,sum4]; grind)

set_option maxHeartbeats 2400000 in
theorem warp_connection (p : WarpPoint (K:=K)) (k i j : Fin 4) :
    christoffel p k i j=p.conn k i j := by
  have hi := p.invertible
  have hh := p.hh
  rcases k with ⟨_ | _ | _ | _ | n, hk⟩ <;> try omega
  all_goals rcases i with ⟨_ | _ | _ | _ | m, hi⟩ <;> try omega
  all_goals rcases j with ⟨_ | _ | _ | _ | o, hj⟩ <;> try omega
  all_goals
    (simp [christoffel,WarpPoint.inverse,WarpPoint.dmetric,WarpPoint.conn,sum4]; grind)

def ricciConn (Γ : Jet4 K) (diffDiv diffTrace : K) (i j : Fin 4) : K :=
  diffDiv-diffTrace+
    sum4 (fun k => sum4 (fun l => Γ k k l*Γ l i j-Γ k j l*Γ l k i))

/-- These two derivative terms are the coordinate derivative traces:
∂ₖΓᵏᵤᵤ and ∂ᵤΓᵏᵤₖ. The first uses r-independence and h normal coordinates,
the second the quotient rule. No Ricci component is an explicit field. -/
def WarpPoint.divDerivative (p : WarpPoint (K:=K)) : K :=
  -p.half*p.invA^2*p.lapH
def WarpPoint.traceDerivative (p : WarpPoint (K:=K)) : K :=
  2*(p.ddA*p.invA-(p.dA*p.invA)^2)

theorem warp_ricci_uu (p : WarpPoint (K:=K)) :
    ricciConn p.conn p.divDerivative p.traceDerivative 0 0 =
    -2*p.ddA*p.invA-p.half*p.invA^2*p.lapH := by
  simp [ricciConn,WarpPoint.conn,WarpPoint.divDerivative,WarpPoint.traceDerivative,sum4]
  grind

/-- ∂r is parallel; both derivative terms for Ric(r,u) and Ric(r,r) vanish.
These are the two algebraic contractions of the same connection. -/
theorem warp_ricci_r (p : WarpPoint (K:=K)) :
    ricciConn p.conn 0 0 1 0=0 ∧ ricciConn p.conn 0 0 1 1=0 := by
  simp [ricciConn,WarpPoint.conn,sum4]; constructor <;> grind

def PulseEquation (P : SampledHistory (K:=K)) (p : WarpPoint (K:=K)) (source : K) :=
    (2*P.F)*ricciConn p.conn p.divDerivative p.traceDerivative 0 0 =
      source*p.invA^2

/-- Same calibrated weight F. The tension and curvature static terms have
already cancelled by the quiet product solution; the right hand side is the
remaining measured null stress. -/
theorem screened_profile_eq (P : SampledHistory (K:=K)) (p : WarpPoint (K:=K))
    (source : K) (eq : PulseEquation P p source) :
    -4*P.F*p.A*p.ddA - P.F*p.lapH=source := by
  have hA := p.invertible
  have hh := p.hh
  unfold PulseEquation at eq
  rw [warp_ricci_uu] at eq
  have h := congrArg (fun z : K => z*p.A^2) eq
  grind

/-- Integrating the pulse equation over the closed screen (mean Laplacian zero):
the explicitly supplied average is linear and normalized, not the resulting
mean equation. This is the algebraic form after Gauss/Stokes is supplied. -/
theorem mean_screen_and_laplacian (F Acc pulseMean : K)
    {X : Type} (avg : (X → K) → K) (pulse lap : X → K)
    (constant : avg (fun _ => Acc)=Acc)
    (linearity : avg (fun x => Acc-F*lap x)=avg (fun _ => Acc)-F*avg lap)
    (meanPulse : avg pulse=pulseMean)
    (stokes : avg lap=0)
    (pointwise : ∀ x, Acc-F*lap x=pulse x) :
    Acc=pulseMean ∧ ∀ x, -F*lap x=pulse x-pulseMean := by
  have eq : (fun x => Acc-F*lap x)=pulse := funext pointwise
  have h := congrArg avg eq
  rw [linearity,constant,stokes,meanPulse] at h
  have ha : Acc=pulseMean := by grind
  exact ⟨ha,by intro x; have he := pointwise x; grind⟩

theorem pulse_focusing (P : SampledHistory (K:=K)) (p : WarpPoint (K:=K)) (source : K)
    (eq : PulseEquation P p source) (hF : 2*P.F≠0) :
    (ricciConn p.conn p.divDerivative p.traceDerivative 0 0 +
      p.H*ricciConn p.conn 0 0 1 0 + (p.half*p.H)^2*ricciConn p.conn 0 0 1 1)
      = (source*p.invA^2)/(2*P.F) := by
  have h := Field.mul_inv_cancel hF
  rw [(warp_ricci_r p).1,(warp_ricci_r p).2,Field.div_eq_mul_inv,←eq]
  grind
end Warp
end SAQG.Sections.Gravity
