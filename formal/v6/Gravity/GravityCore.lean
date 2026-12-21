import Std

/-!
# SAQG / theory long manuscript: local gravity and refinement
Source labels: normal:closure, normal:gain, normal:weak, normal:dewitt, normal:algebra.
All tensors below are local components in an orthonormal rest frame. No assumption
identifies an arbitrary simplex mesh with a smooth Lorentzian solution.
-/

namespace SAQG.Gravity
open Lean.Grind

/-! ## Four-face Gauss law (normal:closure → normal:gain) -/
section Tetrahedron
variable {K : Type} [Field K]

/-- Rest-frame components of four face normals, indexed by spatial coordinate. -/
structure Four (K : Type) where
  a : K
  b : K
  c : K
  d : K
deriving Repr

def flux (w m : Four K) : K := w.a*m.a+w.b*m.b+w.c*m.c+w.d*m.d

def proportional (q A : Four K) (k : K) : Prop :=
  q.a=k*A.a ∧ q.b=k*A.b ∧ q.c=k*A.c ∧ q.d=k*A.d

/-- Independence of three face normals; this is a geometric rank hypothesis, not
a hypothesis about the charge assignment. -/
def rank3 (m : Fin 3 → Four K) : Prop :=
  ∀ x y z : K, (∀ i, x*(m i).a+y*(m i).b+z*(m i).c=0) → x=0 ∧ y=0 ∧ z=0

theorem weighted_closure (m : Fin 3 → Four K) (A q : Four K)
    (hA : ∀ i, flux A (m i) = 0) (hQ : ∀ i, flux q (m i) = 0)
    (hind : rank3 m) (hn : A.d ≠ 0) :
    ∃ k : K, proportional q A k ∧ ∀ l, proportional q A l → l = k := by
  let k := q.d * A.d⁻¹
  have hk : q.d=k*A.d := by
    have hi := Field.inv_mul_cancel hn
    dsimp [k]; grind
  have hlin : ∀ i, (q.a-k*A.a)*(m i).a + (q.b-k*A.b)*(m i).b +
      (q.c-k*A.c)*(m i).c = 0 := by
    intro i
    have ha := hA i
    have hq := hQ i
    dsimp [flux] at ha hq
    have hscaled : k*(A.a*(m i).a+A.b*(m i).b+A.c*(m i).c+A.d*(m i).d) = 0 := by rw [ha]; grind
    grind
  obtain ⟨ha,hb,hc⟩ := hind _ _ _ hlin
  refine ⟨k, ⟨?_,?_,?_,hk⟩, ?_⟩
  · grind
  · grind
  · grind
  · intro l h
    have hl:=h.2.2.2
    have hi := Field.mul_inv_cancel hn
    calc
      l = (l*A.d)*A.d⁻¹ := by grind
      _ = k := by rw [← hl]

/-- On a shared face with the same nonzero area and charge in both orientations
(after identification with the dual), neighbors have the same calibration. -/
theorem shared_face_gain (c₁ c₂ A q : K) (hA : A ≠ 0)
    (h₁ : q=c₁*A) (h₂ : q=c₂*A) : c₁=c₂ := by
  have h : c₁*A=c₂*A := by rw [← h₁, ← h₂]
  have hi := Field.mul_inv_cancel hA
  calc
     c₁ = (c₁*A)*A⁻¹ := by grind
     _ = (c₂*A)*A⁻¹ := by rw [h]
     _ = c₂ := by grind

/-- Actual finite chains of adjacent tetrahedra: no graph connectivity is assumed
for components with no face path. -/
inductive FacePath {V : Type} (adj : V → V → Prop) (s : V) : V → Prop where
  | start : FacePath adj s s
  | next {i j : V} : FacePath adj s i → adj i j → FacePath adj s j

theorem gain_on_face_path {V : Type} (adj : V → V → Prop) (c : V → K)
    (witness : ∀ i j, adj i j → ∃ A q : K, A ≠ 0 ∧ q=c i*A ∧ q=c j*A)
    {i j : V} (p : FacePath adj i j) : c i = c j := by
  induction p with
  | start => rfl
  | next p a ih =>
    obtain ⟨A,q,hA,h₁,h₂⟩ := witness _ _ a
    exact ih.trans (shared_face_gain _ _ A q hA h₁ h₂)
end Tetrahedron

/-! ## Local ADM shear/trace algebra (normal:dewitt, normal:algebra) -/
section ADM
variable {K : Type} [CommRing K]

/-- Components xx, yy, zz, xy, xz, yz, using an orthonormal spatial triad. -/
structure Sym3 (K : Type) where
  xx : K
  yy : K
  zz : K
  xy : K
  xz : K
  yz : K
deriving Repr

def tr (s : Sym3 K) := s.xx+s.yy+s.zz
def pair (s p : Sym3 K) :=
  s.xx*p.xx+s.yy*p.yy+s.zz*p.zz+2*(s.xy*p.xy+s.xz*p.xz+s.yz*p.yz)
def iso (x : K) : Sym3 K := ⟨x,x,x,0,0,0⟩
def shift (s : Sym3 K) (x : K) : Sym3 K := ⟨s.xx-x,s.yy-x,s.zz-x,s.xy,s.xz,s.yz⟩
def kinetic (s : Sym3 K) : K := pair s s - tr s * tr s

/-- Decompose when the mean m is specified by 3m=tr; works over reals without
fixing a choice of real implementation. This version avoids division in all
commutative rings. -/
theorem dewitt_split (s : Sym3 K) (m : K) (hm : 3*m = tr s) :
  tr (shift s m) = 0 ∧ kinetic s = pair (shift s m) (shift s m)-6*m^2 := by
  dsimp [tr, kinetic, shift, pair] at *
  constructor <;> grind

theorem pure_trace (v : K) : kinetic (iso v) = -6*v^2 := by
  dsimp [kinetic,tr,pair,iso]; grind

/-- Shears and the trace are orthogonal for the spatial tensor contraction. -/
theorem shear_orthogonal (s : Sym3 K) (hs : tr s = 0) (v : K) :
    pair s (iso v) = 0 := by
  dsimp [tr] at hs
  dsimp [pair,iso]; grind

/-- Contraction of the curvature variation with a deformed ADM trace-reversed
momentum. The left is (p - b tr(p)I):(h - tr(h)I). Reversing the sign gives
the manuscript's curvature variation. The unwanted term is exactly 2b-1. -/
theorem adm_trace_anomaly (p h : Sym3 K) (b : K) :
  pair (shift p (b*tr p)) (shift h (tr h)) =
    pair p h+(2*b-1)*(tr p)*(tr h) := by
  dsimp [pair,shift,tr]; grind

theorem adm_trace_cancels (p h : Sym3 K) (b : K) (hb : 2*b=1) :
  pair (shift p (b*tr p)) (shift h (tr h))=pair p h := by
  rw [adm_trace_anomaly,hb]; grind

/-- Necessity, not just sufficiency: test the proposed universal cancellation on
the rank-one unit xx tensor. This is only the pointwise contraction before the
continuum integrations by parts. -/
theorem adm_trace_unique (b : K)
    (hc : ∀ p h : Sym3 K, pair (shift p (b*tr p)) (shift h (tr h))=pair p h) :
    2*b=1 := by
  let e : Sym3 K := ⟨1,0,0,0,0,0⟩
  have he := hc e e
  rw [adm_trace_anomaly] at he
  dsimp [tr,pair,e] at he; grind
end ADM
end SAQG.Gravity

namespace SAQG.Gravity
open Lean.Grind

/-! ## Why differentiation commutes with this limit, conditionally
A sequence index n parametrizes refinement. For a smooth one-parameter metric
family write f n t for the finite action, f₀ t for the limiting action.
This lemma does not prove the mesh/Taylor bounds. It proves that the stated
pointwise convergence and *uniform* finite-difference control imply agreement
of second variations. No hypothesis assumes convergence of the Hessians.
-/
section Refinement
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- Absolute error at most e without requiring a particular norm implementation. -/
def close (e x y : K) : Prop := -e ≤ x-y ∧ x-y ≤ e
def converges (f : Nat → K) (x : K) : Prop :=
  ∀ e : K, 0<e → ∃ N : Nat, ∀ n, N≤n → close e (f n) x

/-- Numerator of the centered second difference, not a formal derivative. -/
def centered (f : K → K) (d : K) : K := f d - 2*f 0 + f (-d)

/-- Fixed-step limits of the three sampled actions can be combined. -/
theorem centered_converges (f : Nat → K → K) (s : K → K)
    (hf : ∀ t, converges (fun n => f n t) (s t)) (d : K) :
    converges (fun n => centered (f n) d) (centered s d) := by
  intro e he
  have ha : 0<e/4 := by grind
  obtain ⟨N₁,h₁⟩ := hf d _ ha
  obtain ⟨N₂,h₂⟩ := hf 0 _ ha
  obtain ⟨N₃,h₃⟩ := hf (-d) _ ha
  refine ⟨N₁+N₂+N₃, ?_⟩
  intro n hn
  have a:=h₁ n (by omega)
  have b:=h₂ n (by omega)
  have c:=h₃ n (by omega)
  dsimp [centered,close] at *
  constructor <;> grind

/-- Epsilon form of a uniform Taylor estimate for the centered stencil.
Scaling by d² avoids division. Such a bound follows from bounded third
derivatives on a fixed parameter interval (not proved here). -/
def uniformSecond (f : Nat → K → K) (H : Nat → K) : Prop :=
  ∀ e : K, 0<e → ∃ r : K, 0<r ∧ ∀ d, 0<d → d≤r →
    ∀ n, close (e*(d*d)) (H n*(d*d)) (centered (f n) d)

theorem hessian_limit (f : Nat → K → K) (s : K → K) (H : Nat → K) (H₀ : K)
    (hf : ∀ t, converges (fun n => f n t) (s t))
    (uniform : uniformSecond f H)
    (smooth : uniformSecond (fun _ => s) (fun _ => H₀)) :
    converges H H₀ := by
  intro e he
  have he' : 0<e/3 := by grind
  obtain ⟨r,hr,hu⟩ := uniform (e/3) he'
  obtain ⟨t,ht,hv⟩ := smooth (e/3) he'
  obtain ⟨d, hd, hdr, hdt⟩ : ∃ d : K, 0<d ∧ d≤r ∧ d≤t := by
    by_cases h:r≤t
    · exact ⟨r,hr,by grind,h⟩
    · exact ⟨t,ht,by grind,by grind⟩
  have hp : 0<d*d := OrderedRing.mul_pos hd hd
  have he'' : 0<(e/3)*(d*d) := OrderedRing.mul_pos he' hp
  obtain ⟨N,hN⟩ := centered_converges f s hf d _ he''
  refine ⟨N, ?_⟩
  intro n hn
  have a:=hu d hd hdr n
  have b:=hN n hn
  have c:=hv d hd hdt 0
  change close ((e/3)*(d*d)) (H₀*(d*d)) (centered s d) at c
  dsimp only [close] at a b c ⊢
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  obtain ⟨c₁,c₂⟩ := c
  have eq : e / 3 * (d*d) + e / 3 * (d*d) + e / 3 * (d*d) = e*(d*d) := by grind
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
    grind
end Refinement
end SAQG.Gravity

namespace SAQG.Gravity
open Lean.Grind

section Bounds
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]

/-- A small positive scale bounded by a prescribed radius, 1, and e/(1+C).
The bound C*d ≤ e remains useful when C=0. -/
private theorem smallScale (C e R : K) (hC : 0≤C) (he : 0<e) (hR : 0<R) :
    ∃ d : K, 0<d ∧ d≤R ∧ d≤1 ∧ C*d≤e := by
  have h1 : 0<C+1 := by grind
  have hi : 0<(C+1)⁻¹ := Field.IsOrdered.inv_pos_iff.mpr h1
  have hinv := Field.mul_inv_cancel (show C+1≠0 by grind)
  let t := e*(C+1)⁻¹
  have ht : 0<t := OrderedRing.mul_pos he hi
  have ht' : (C+1)*t=e := by dsimp [t]; grind
  obtain ⟨u,hu,hur,hut⟩ : ∃ u : K, 0<u ∧ u≤R ∧ u≤t := by
    by_cases h : R≤t
    · exact ⟨R,hR,by grind,h⟩
    · exact ⟨t,ht,by grind,by grind⟩
  obtain ⟨d,hd,hdu,hd1⟩ : ∃ d : K, 0<d ∧ d≤u ∧ d≤1 := by
    by_cases h : u≤1
    · exact ⟨u,hu,by grind,h⟩
    · exact ⟨1,by grind,by grind,by grind⟩
  have hdt : d≤t := by grind
  have hmul := OrderedRing.mul_le_mul_of_nonneg_left hdt (show 0≤C+1 by grind)
  exact ⟨d, hd, by grind, hd1, by grind⟩

/-- The manuscript's uniform O(d) second-difference error is a consequence
of a common O(d³) remainder *for the unnormalized numerator*. No derivative
bound on just a single mesh is substituted for the uniform bound. -/
theorem uniform_of_cubic (f : Nat → K → K) (H : Nat → K)
    (C R : K) (hC : 0≤C) (hR : 0<R)
    (hT : ∀ n d, 0<d → d≤R → close (C*(d*d*d)) (H n*(d*d)) (centered (f n) d)) :
    uniformSecond f H := by
  intro e he
  obtain ⟨r,hr,hrR,_,hCr⟩ := smallScale C e R hC he hR
  refine ⟨r,hr,?_⟩
  intro d hd hdr n
  have hcd := OrderedRing.mul_le_mul_of_nonneg_left hdr hC
  have hprod := OrderedRing.mul_le_mul_of_nonneg_right
    (show C*d≤e by grind) (show 0≤d*d by have := OrderedRing.mul_pos hd hd; grind)
  have ht := hT n d hd (by grind)
  dsimp [close] at ht ⊢
  obtain ⟨a,b⟩ := ht
  constructor <;> grind

/-- Weak action error transfer on a compact smooth test. A n is tested Regge
action, S is tested continuum action, B n r and b r are the localized flat
comparisons. The estimates are assumed only eventually in n for each fixed
positive r; no uniform convergence as r→0 is used. -/
theorem weak_action_limit (A : Nat → K) (S : K) (B : Nat → K → K) (b : K → K)
    (C R : K) (hC : 0≤C) (hR : 0<R)
    (flat : ∀ r, 0<r → r≤R → converges (fun n => B n r) (b r))
    (localize : ∀ r, 0<r → r≤R → ∃ M : Nat, ∀ n, M≤n → close (C*(r*r)) (A n) (B n r))
    (smooth : ∀ r, 0<r → r≤R → close (C*(r*r)) S (b r)) :
    converges A S := by
  intro e he
  have he' : 0<e/3 := by grind
  obtain ⟨r,hr,hrR,hr1,hCr⟩ := smallScale C (e/3) R hC he' hR
  have hCr0 := OrderedRing.mul_le_mul_of_nonneg_left (show 0≤r by grind) hC
  have hle := OrderedRing.mul_le_mul_of_nonneg_left hr1 (show 0≤C*r by grind)
  obtain ⟨M,hM⟩ := localize _ hr hrR
  obtain ⟨N,hN⟩ := flat _ hr hrR _ he'
  refine ⟨M+N,?_⟩
  intro n hn
  obtain ⟨a₁,a₂⟩ := hM n (by omega)
  obtain ⟨b₁,b₂⟩ := hN n (by omega)
  obtain ⟨c₁,c₂⟩ := smooth r hr hrR
  dsimp [close]; constructor <;> grind
end Bounds
end SAQG.Gravity

namespace SAQG.Gravity
open Lean.Grind

section Finite
variable {K : Type} [CommRing K] {X Y : Type}

/-- A finite incidence sum with its input enumeration explicit. -/
def tot (xs : List X) (f : X → K) : K :=
  match xs with
  | [] => 0
  | x::ys => f x + tot ys f

theorem tot_ext (xs : List X) (f g : X → K) (h : ∀ x, f x=g x) :
    tot xs f=tot xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [tot,h x,ih]

theorem tot_add (xs : List X) (f g : X → K) :
    tot xs (fun x => f x+g x) = tot xs f+tot xs g := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_smul (xs : List X) (c : K) (f : X → K) :
    tot xs (fun x => c*f x) = c*tot xs f := by
  induction xs with
  | nil => simp only [tot]; grind
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_muls (xs : List X) (f : X → K) (c : K) :
    tot xs (fun x => f x*c) = tot xs f*c := by
  have h := tot_ext xs (fun x => f x*c) (fun x => c*f x) (by intro x; grind)
  rw [h,tot_smul]; grind

theorem tot_zero (xs : List X) : tot xs (fun _ => (0:K)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [tot,ih]; grind

theorem tot_swap (xs : List X) (ys : List Y) (f : X → Y → K) :
    tot xs (fun x => tot ys (f x)) = tot ys (fun y => tot xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [tot]; rw [tot_zero]
  | cons x xs ih => simp only [tot,ih,tot_add]

/-- Signed virtual-work data for one incidence; outside true tetrahedron/hinge
incidences take all three m entries to be zero. v absorbs the tetrahedral
future/past sign. hdiff is the geometric normal-variation formula; hclose is
the source-free Gauss constraint. The weighted Schläfli identity is derived,
not put in the input. -/
theorem schlafli {H T : Type} (hs : List H) (ts : List T)
    (q dθ : H → K) (m : H → T → Fin 3 → K) (v : T → Fin 3 → K)
    (hdiff : ∀ h, dθ h=tot ts (fun t => (m h t 0)*(v t 0) +
                                      (m h t 1)*(v t 1) + (m h t 2)*(v t 2)))
    (hclose : ∀ t i, tot hs (fun h => q h*(m h t i))=0) :
    tot hs (fun h => q h*dθ h)=0 := by
  let ff := fun h t => q h*(m h t 0)*(v t 0) +
               q h*(m h t 1)*(v t 1) + q h*(m h t 2)*(v t 2)
  have hrow : ∀ h, q h*dθ h=tot ts (ff h) := by
    intro h; rw [hdiff,←tot_smul]
    apply tot_ext; intro t; dsimp [ff]; grind
  rw [tot_ext _ _ _ hrow, tot_swap]
  have hcol : ∀ t, tot hs (fun h => ff h t)=0 := by
    intro t
    dsimp [ff]
    rw [tot_add,tot_add,tot_muls,tot_muls,tot_muls]
    rw [hclose,hclose,hclose]
    grind
  rw [tot_ext _ _ _ hcol, tot_zero]

/-- Discrete Regge edge stationary equation, conditional on actual independent
edge variation and the stated triangle area differential. The product rule's
angle term cancels by the Schläfli identity; 2F dA becomes F L cot(phi).
Terms outside the varying star have zero derivatives/weights. -/
theorem regge_edge_balance {H : Type} (hs : List H) (F L matter : K)
    (A dA defect dDefect cot : H → K)
    (hArea : ∀ h, 2*dA h=L*cot h)
    (hAngle : tot hs (fun h => A h*dDefect h)=0)
    (stationary : 2*F*tot hs (fun h => dA h*defect h+A h*dDefect h)+matter=0) :
    F*L*tot hs (fun h => defect h*cot h)+matter=0 := by
  rw [tot_add,hAngle] at stationary
  have h₁ := tot_smul hs (2:K) (fun h => dA h*defect h)
  have h₂ := tot_ext hs (fun h => 2*(dA h*defect h))
    (fun h => L*(defect h*cot h)) (by intro h; have := hArea h; grind)
  rw [tot_smul] at h₂
  rw [tot_smul] at h₂
  grind
end Finite
end SAQG.Gravity

namespace SAQG.Gravity
open Lean.Grind
section HingeErrors
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
 [Std.LawfulOrderLT K] [OrderedRing K] {H : Type}

/-- Number of hinges O(a⁻⁴) and an O(a⁴r²) signed error at each hinge
give an O(r²) total without assuming coherent signs. The input list may
represent one partition patch or assembled weighted hinge contributions. -/
theorem hinge_remainder (hs : List H) (E : H → K) (C M a r : K)
    (hC : 0≤C) (count : (tot hs (fun _ => (1:K)))*(a^4)≤M)
    (hE : ∀ h, h ∈ hs → close (C*(a^4)*(r*r)) (E h) 0) :
    close ((M*C)*(r*r)) (tot hs E) 0 := by
  let b := C*(a^4)*(r*r)
  have sumBd : ∀ xs : List H, (∀ h, h∈xs → close b (E h) 0) →
      close ((tot xs (fun _ => (1:K)))*b) (tot xs E) 0 := by
    intro xs
    induction xs with
    | nil => intro _; simp only [close,tot]; constructor <;> grind
    | cons x xs ih =>
      intro h
      have h₁ := h x (by simp)
      have h₂ := ih (fun y hy => h y (by simp [hy]))
      obtain ⟨h₁a,h₁b⟩ := h₁
      obtain ⟨h₂a,h₂b⟩ := h₂
      dsimp [close,tot]; constructor <;> grind
  obtain ⟨u,v⟩ := sumBd hs hE
  have hr2 : 0≤r*r := by have hsquare := OrderedRing.sq_nonneg (a:=r); grind
  have hmult := OrderedRing.mul_le_mul_of_nonneg_right count
    (show 0≤C*(r*r) by
       have := OrderedRing.mul_le_mul_of_nonneg_right hC hr2
       grind)
  dsimp only [b] at u v
  dsimp [close]; constructor <;> grind
end HingeErrors
end SAQG.Gravity
