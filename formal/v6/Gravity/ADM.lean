import Gravity.ContinuumReal

/-! Local ADM §8.6 on a single calibrated smooth-sampling sector. Explicit
velocity Legendre transform, conformal trace sign and metric source projection
do not assert finite-mesh canonical gauge invariance. -/
namespace SAQG.Sections.Gravity
open SAQG.Gravity
set_option linter.unusedVariables false

section Algebra
variable {K : Type} [Lean.Grind.Field K]
def matAdd (m n : Sym3 K) : Sym3 K :=
  ⟨m.xx+n.xx,m.yy+n.yy,m.zz+n.zz,m.xy+n.xy,m.xz+n.xz,m.yz+n.yz⟩
def matMul (c : K) (m : Sym3 K) : Sym3 K :=
  ⟨c*m.xx,c*m.yy,c*m.zz,c*m.xy,c*m.xz,c*m.yz⟩

theorem kinetic_path (m s : Sym3 K) (a : K) :
    kinetic (matAdd m (matMul a s)) =
      kinetic m + 2*a*(pair m s-tr m*tr s)+a^2*kinetic s := by
  simp [kinetic,matAdd,matMul,pair,tr]; grind

/-- Momentum definition is the actual derivative coefficient of the local
kinetic polynomial; f=F sqrt(q), not an independent boost charge. -/
def localMomentum (f : K) (k : Sym3 K) : Sym3 K := matMul f (shift k (tr k))

theorem momentum_pair (f : K) (k s : Sym3 K) :
    pair (localMomentum f k) s=f*(pair k s-tr k*tr s) := by
  simp [localMomentum,matMul,shift,pair,tr]; grind

theorem invert_momentum (f ifc half : K) (hf : f*ifc=1) (h2 : 2*half=1)
    (k : Sym3 K) :
    matMul ifc (shift (localMomentum f k) (half*tr (localMomentum f k)))=k := by
  rcases k with ⟨p,q,r,u,v,w⟩
  simp [localMomentum,matMul,shift,tr]
  have a : ifc * (f * (p-(p+q+r)) - half * (f * (p-(p+q+r)) + f*(q-(p+q+r)) + f*(r-(p+q+r))))=p := by grind
  have b : ifc * (f * (q-(p+q+r)) - half * (f * (p-(p+q+r)) + f*(q-(p+q+r)) + f*(r-(p+q+r))))=q := by grind
  have c : ifc * (f * (r-(p+q+r)) - half * (f * (p-(p+q+r)) + f*(q-(p+q+r)) + f*(r-(p+q+r))))=r := by grind
  have d : ifc*(f*u)=u := by grind
  have e : ifc*(f*v)=v := by grind
  have g : ifc*(f*w)=w := by grind
  simp [a,b,c,d,e,g]

/-- The actual local Legendre transform, at fixed lapse and shift with
σ the spatial curvature. Factor 2N converts the extrinsic-curvature test
to a metric velocity test. -/
theorem legendre_normal (f ifc half N σ : K) (hf : f*ifc=1) (hh : 2*half=1)
    (k : Sym3 K) :
    let π:=localMomentum f k
    (2*N)*pair π k - f*N*(σ+kinetic k) =
      N*(ifc*(pair π π-half*(tr π)^2) - f*σ) := by
  dsimp [localMomentum,matMul,shift,pair,tr,kinetic]
  grind

/-- Projection of the same calibrated metric equation onto a null probe. A
nonzero inverse needs a calibrated nonzero F. No background stress proportional
to the metric can enter this reading. -/
theorem null_projection (P : SampledHistory (K:=K)) (Ric Rscalar metricNull stressNull half : K)
    (null : metricNull=0)
    (fromEuler : 2*P.F*(Ric-half*Rscalar*metricNull)=stressNull)
    (Fne : 2*P.F≠0) : Ric=stressNull/(2*P.F) := by
  have hi:=Lean.Grind.Field.mul_inv_cancel Fne
  have h := congrArg (fun x : K => x*(2*P.F)⁻¹) fromEuler
  rw [Lean.Grind.Field.div_eq_mul_inv]
  grind
end Algebra

section RealADM
open Filter Topology
/-- Along an actual straight coframe velocity line with lapse held fixed,
the second derivative of the kinetic action is exactly the DeWitt form;
this is a real derivative, not a directional Hessian asserted as input.  The
subpicked frame has the shift subtracted and k is the base extrinsic curvature.
The parameter x updates k by (x/N) S, as δ qdot = 2 S. -/
theorem real_adm_hessian (P : SampledHistory (K:=ℝ))
    (volume N curvature : ℝ) (hN : N≠0) (k S : Sym3 ℝ) :
    iteratedDeriv 2 (fun x : ℝ =>
      P.F*N*volume*(curvature+kinetic (matAdd k (matMul (x/N) S)))) 0 =
    (2*P.F*volume/N)*kinetic S := by
  let a := P.F*N*volume*(curvature+kinetic k)
  let b := P.F*N*volume*(2*(pair k S-tr k*tr S)/N)
  let c := P.F*N*volume*(kinetic S/N^2)
  have heq : (fun x : ℝ => P.F*N*volume*(curvature+kinetic (matAdd k (matMul (x/N) S)))) =
      fun x => a+b*x+c*x^2 := by
    funext x; rw [kinetic_path]; dsimp [a,b,c]; ring
  rw [heq]
  have hd (x : ℝ) : HasDerivAt (fun x => a+b*x+c*x^2) (b+2*c*x) x := by
    convert ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
      (((hasDerivAt_id x).pow 2).const_mul c) using 1
    · funext y; simp
    · simp; ring
  have he (x : ℝ) : HasDerivAt (fun x => b+2*c*x) (2*c) x := by
    convert (hasDerivAt_const x b).add ((hasDerivAt_id x).const_mul (2*c)) using 1
    funext y; simp; ring
  rw [show (2:ℕ) = 1+1 by decide, iteratedDeriv_succ', iteratedDeriv_one]
  have hfun : (deriv fun x => a+b*x+c*x^2) = (fun x => b+2*c*x) :=
    funext (fun x => (hd x).deriv)
  rw [hfun,(he 0).deriv]
  dsimp [c]
  field_simp
end RealADM
end SAQG.Sections.Gravity
