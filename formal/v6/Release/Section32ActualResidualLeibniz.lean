import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! The physical residual product is differentiated, not replaced by a
chosen cubic dressing. Mixed Fréchet directions and the actual moving
kernel stay visible. On-shell external directions eliminate precisely the
terms in rev:ricci which place too few derivatives on a residual. -/
namespace SAQG.Release.Section32
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def residualPartial (a : V) (f : V→ℝ) (q : V) : ℝ := fderiv ℝ f q a

def residualJet (dirs : List V) (f : V→ℝ) : V→ℝ :=
  match dirs with
  | [] => f
  | a::as => residualPartial a (residualJet as f)

private theorem residualPartial_smooth (a : V) (f : V→ℝ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (residualPartial a f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem residualJet_smooth (l : List V) (f : V→ℝ) (F : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (residualJet l f) := by
  induction l with
  | nil => exact F
  | cons a as H => exact residualPartial_smooth a _ H

private theorem residualPartial_add (a : V) (f g : V→ℝ)
    (F : ContDiff ℝ ∞ f) (G : ContDiff ℝ ∞ g) :
    residualPartial a (fun q=>f q+g q)=(fun q=>residualPartial a f q+residualPartial a g q) := by
  funext q
  unfold residualPartial
  rw [fderiv_fun_add (F.differentiable (by simp) q) (G.differentiable (by simp) q)]
  rfl

private theorem residualPartial_mul (a : V) (f g : V→ℝ)
    (F : ContDiff ℝ ∞ f) (G : ContDiff ℝ ∞ g) :
    residualPartial a (fun q=>f q*g q)=(fun q=>residualPartial a f q*g q+f q*residualPartial a g q) := by
  funext q
  unfold residualPartial
  rw [fderiv_fun_mul (F.differentiable (by simp) q) (G.differentiable (by simp) q)]
  change f q*fderiv ℝ g q a+g q*fderiv ℝ f q a=_
  ring

private theorem residualPartial_triple (a : V) (f b g : V→ℝ)
    (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b) (G : ContDiff ℝ ∞ g) :
    residualPartial a (fun q=>f q*b q*g q)=
      (fun q=>residualPartial a f q*b q*g q+f q*residualPartial a b q*g q+
        f q*b q*residualPartial a g q) := by
  rw [residualPartial_mul a (fun q=>f q*b q) g (F.mul B) G,residualPartial_mul a f b F B]
  funext q
  ring

private def residualAssignments : List V→List (List V×List V×List V)
  | [] => [([],[],[])]
  | a::as =>
    let p := residualAssignments as
    p.map (fun p=>(a::p.1,p.2.1,p.2.2))++
    p.map (fun p=>(p.1,a::p.2.1,p.2.2))++
    p.map (fun p=>(p.1,p.2.1,a::p.2.2))

private theorem residualPartial_list_sum {ι : Type*} (a : V) (p : List ι) (f : ι→V→ℝ)
    (F : ∀ i,ContDiff ℝ ∞ (f i)) :
    residualPartial a (fun q=>(p.map (fun i=>f i q)).sum)=
      (fun q=>(p.map (fun i=>residualPartial a (f i) q)).sum) := by
  have S (l : List ι) : ContDiff ℝ ∞ (fun q=>(l.map (fun i=>f i q)).sum) := by
    induction l with
    | nil => exact contDiff_const
    | cons i l H => exact (F i).add H
  induction p with
  | nil => funext q; simp [residualPartial]
  | cons i p H =>
    change residualPartial a (fun q=>f i q+(p.map (fun j=>f j q)).sum)=_
    rw [residualPartial_add a (f i) _ (F i) (S p),H]
    rfl

theorem actual_residual_product_mixed_derivative
    (l : List V) (f b g : V→ℝ) (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b) (G : ContDiff ℝ ∞ g) :
    residualJet l (fun q=>f q*b q*g q)=
      (fun q=>((residualAssignments l).map (fun p=>
        residualJet p.1 f q*residualJet p.2.1 b q*residualJet p.2.2 g q)).sum) := by
  induction l with
  | nil => funext q; simp [residualJet,residualAssignments]
  | cons a as H =>
    change residualPartial a (residualJet as (fun q=>f q*b q*g q))=_
    rw [H]
    let t := fun (p : List V×List V×List V) q=>
      residualJet p.1 f q*residualJet p.2.1 b q*residualJet p.2.2 g q
    have T (p : List V×List V×List V) : ContDiff ℝ ∞ (t p) :=
      ((residualJet_smooth p.1 f F).mul (residualJet_smooth p.2.1 b B)).mul
        (residualJet_smooth p.2.2 g G)
    rw [residualPartial_list_sum a (residualAssignments as) t T]
    funext q
    change ((residualAssignments as).map (fun p=>residualPartial a
      (fun q=>residualJet p.1 f q*residualJet p.2.1 b q*residualJet p.2.2 g q) q)).sum=_
    simp_rw [residualPartial_triple a _ _ _ (residualJet_smooth _ f F)
      (residualJet_smooth _ b B) (residualJet_smooth _ g G)]
    simp only [residualAssignments,List.map_append,List.sum_append,List.map_map,Function.comp_def,residualJet]
    simp only [List.sum_map_add]

theorem actual_quadratic_residual_product
    (f b g : V→ℝ) (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b) (G : ContDiff ℝ ∞ g)
    (q a c : V) (f0 : f q=0) (g0 : g q=0) :
    residualJet [a,c] (fun q=>f q*b q*g q) q=
      residualPartial a f q*b q*residualPartial c g q+
      residualPartial c f q*b q*residualPartial a g q := by
  rw [actual_residual_product_mixed_derivative _ _ _ _ F B G]
  simp [residualAssignments,residualJet,f0,g0]

/-- Vacuum residual zero, one open leg and two null physical legs.
Derivatives of the actual kernel itself disappear, without freezing it. -/
theorem actual_on_shell_cubic_residual_product
    (f b g : V→ℝ) (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b) (G : ContDiff ℝ ∞ g)
    (q a c v : V) (f0 : f q=0) (g0 : g q=0)
    (fa : residualPartial a f q=0) (fc : residualPartial c f q=0)
    (ga : residualPartial a g q=0) (gc : residualPartial c g q=0) :
    residualJet [a,c,v] (fun q=>f q*b q*g q) q=
      residualPartial v f q*b q*residualJet [a,c] g q+
      residualJet [a,c] f q*b q*residualPartial v g q := by
  rw [actual_residual_product_mixed_derivative _ _ _ _ F B G]
  simp [residualAssignments,residualJet,f0,g0,fa,fc,ga,gc]
  ring

/-- Every external leg is physically null under the Hessian. The six
ordered pair partitions precede the 1/2 factor in the true action. -/
theorem actual_on_shell_quartic_residual_product
    (f b g : V→ℝ) (F : ContDiff ℝ ∞ f) (B : ContDiff ℝ ∞ b) (G : ContDiff ℝ ∞ g)
    (q a c d e : V) (f0 : f q=0) (g0 : g q=0)
    (fa : residualPartial a f q=0) (fc : residualPartial c f q=0)
    (fd : residualPartial d f q=0) (fe : residualPartial e f q=0)
    (ga : residualPartial a g q=0) (gc : residualPartial c g q=0)
    (gd : residualPartial d g q=0) (ge : residualPartial e g q=0) :
    residualJet [a,c,d,e] (fun q=>f q*b q*g q) q=
      residualJet [a,c] f q*b q*residualJet [d,e] g q+
      residualJet [a,d] f q*b q*residualJet [c,e] g q+
      residualJet [a,e] f q*b q*residualJet [c,d] g q+
      residualJet [c,d] f q*b q*residualJet [a,e] g q+
      residualJet [c,e] f q*b q*residualJet [a,d] g q+
      residualJet [d,e] f q*b q*residualJet [a,c] g q := by
  rw [actual_residual_product_mixed_derivative _ _ _ _ F B G]
  simp [residualAssignments,residualJet,f0,g0,fa,fc,fd,fe,ga,gc,gd,ge]
  ring

#print axioms actual_residual_product_mixed_derivative
#print axioms actual_quadratic_residual_product
#print axioms actual_on_shell_cubic_residual_product
#print axioms actual_on_shell_quartic_residual_product
end
end SAQG.Release.Section32
