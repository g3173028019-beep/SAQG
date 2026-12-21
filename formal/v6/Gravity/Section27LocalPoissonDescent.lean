import Gravity.Section27HarmonicSquareDescent
import Gravity.Section27SquareLaplacian

/-! Local inhomogeneous descent through the actual §27 square branch.
For the annular pulse subfamily a locally constant physical forcing
admits an explicit smooth particular solution. No global torus solution
is assumed to exist in this module. -/
namespace SAQG.Full.Gravity.ProductScreen
open Complex InnerProductSpace Laplacian Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000

private theorem square_Cinf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) pillowSquare := by
  unfold pillowSquare
  fun_prop

private theorem laplacian_linear_square (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    Δ (fun w=> (L w)^2) z = 2*(L 1)^2+2*(L I)^2 := by
  have F (x : ℂ) : fderiv ℝ (fun w=>(L w)^2) x=(2*L x) • L := by
    have G := (L.hasFDerivAt (x:=x)).mul (L.hasFDerivAt (x:=x))
    change HasFDerivAt (fun w=>L w*L w) (L x • L+L x • L) x at G
    rw [← add_smul,show L x+L x=2*L x by ring] at G
    simpa only [pow_two] using G.fderiv
  have D := ((L.hasFDerivAt (x:=z)).const_mul (2:ℝ)).smul_const L
  have E := (D.congr_of_eventuallyEq (Eventually.of_forall F)).fderiv
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Fin.isValue,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  rw [E]
  change (2*L 1)*L 1+(2*L I)*L I=_
  ring

theorem pillow_normSq_laplacian (z : ℂ) : Δ (fun w : ℂ=>Complex.normSq w) z=4 := by
  have E : (fun w : ℂ=>Complex.normSq w)=
      (fun w=>(Complex.reCLM w)^2)+(fun w=>(Complex.imCLM w)^2) := by
    funext w
    simp only [Complex.normSq_apply,Pi.add_apply,Complex.reCLM_apply,Complex.imCLM_apply,pow_two]
  have R : ContDiffAt ℝ 2 (fun w=>(Complex.reCLM w)^2) z :=
    (Complex.reCLM.contDiff.pow 2).contDiffAt
  have T : ContDiffAt ℝ 2 (fun w=>(Complex.imCLM w)^2) z :=
    (Complex.imCLM.contDiff.pow 2).contDiffAt
  rw [E,R.laplacian_add T,laplacian_linear_square,laplacian_linear_square]
  norm_num

def pillowConstantParticular (c : ℝ) (w : ℂ) := (c/4)*Complex.normSq w

theorem pillow_constant_particular_smooth (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pillowConstantParticular c) := by
  have N : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ=>Complex.normSq w) := by
    change ContDiff ℝ _ (fun w : ℂ=>w.re*w.re+w.im*w.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact contDiff_const.mul N

theorem pillow_constant_particular_laplacian (c : ℝ) (z : ℂ) :
    Δ (pillowConstantParticular c) z=c := by
  have H : ContDiffAt ℝ 2 (fun w : ℂ=>Complex.normSq w) z := by
    change ContDiffAt ℝ _ (fun w : ℂ=>w.re*w.re+w.im*w.im) z
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).contDiffAt
  change Δ ((c/4) • fun w : ℂ=>Complex.normSq w) z=c
  rw [laplacian_smul _ H,pillow_normSq_laplacian,smul_eq_mul]
  ring

/-- A C² invariant torus solution of the lifted equation descends
smoothly provided the physical forcing has a smooth local particular
solution. This requirement is discharged explicitly for the locally
constant forcing of the annular specimen below. -/
theorem pillowcase_local_poisson_descends_with_particular (u rhs p : ℂ→ℝ)
    (U : ContDiffAt ℝ 2 u 0)
    (P : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p 0)
    (IE : ∀ᶠ z in 𝓝 (0:ℂ), u (-z)=u z)
    (UE : Δ u =ᶠ[𝓝 (0:ℂ)] pillowLiftDensity rhs)
    (PE : Δ p =ᶠ[𝓝 (0:ℂ)] rhs) :
    ∃ h : ℂ→ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h 0 ∧
      (Δ h =ᶠ[𝓝 (0:ℂ)] rhs) ∧ (u =ᶠ[𝓝 (0:ℂ)] h ∘ pillowSquare) := by
  have P2 : ContDiffAt ℝ 2 p 0 := P.of_le (by simp)
  have S0 : pillowSquare 0=0 := by simp [pillowSquare]
  have PP : ContDiffAt ℝ 2 (p ∘ pillowSquare) 0 :=
    (show ContDiffAt ℝ 2 p (pillowSquare 0) by rw [S0]; exact P2).comp 0
      (square_Cinf.contDiffAt.of_le (by simp))
  have SS : Tendsto pillowSquare (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
    have C : ContinuousAt pillowSquare (0:ℂ) := square_Cinf.continuous.continuousAt
    simpa only [S0] using C.tendsto
  have PL : Δ (p ∘ pillowSquare) =ᶠ[𝓝 (0:ℂ)] pillowLiftDensity rhs := by
    have P2e : ∀ᶠ w in 𝓝 (0:ℂ), ContDiffAt ℝ 2 p w := P2.eventually (by simp)
    filter_upwards [SS.eventually P2e,SS.eventually PE] with z J E
    change Δ (p ∘ pillowSquare) z=4*normSq z*rhs (z^2)
    rw [pillow_square_laplacian_pullback p z J]
    change _=4*normSq z*rhs (pillowSquare z)
    rw [E]
  let rem := u-p ∘ pillowSquare
  have RH : HarmonicAt rem 0 := by
    refine ⟨U.sub PP,?_⟩
    filter_upwards [U.laplacian_sub_nhds PP,UE,PL] with z H A B
    change Δ rem z=0
    change Δ rem z=Δ u z-Δ (p ∘ pillowSquare) z at H
    rw [H,A,B,sub_self]
  have RE : ∀ᶠ z in 𝓝 (0:ℂ), rem (-z)=rem z := by
    filter_upwards [IE] with z R
    change u (-z)-p ((-z)^2)=u z-p (z^2)
    rw [R,(show Even (2:ℕ) by decide).neg_pow]
  obtain ⟨g,HG,BE⟩ := harmonic_even_germ_descends_square rem RH RE
  have G : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g 0 := (_root_.HarmonicAt.analyticAt HG).contDiffAt
  refine ⟨p+g,P.add G,?_,?_⟩
  · filter_upwards [P2.laplacian_add_nhds HG.1,PE,HG.2] with z A B C
    change Δ (p+g) z=Δ p z+Δ g z at A
    change Δ g z=0 at C
    rw [A,B,C,add_zero]
  · filter_upwards [BE] with z E
    change g (z^2)=u z-p (z^2) at E
    change u z=p (z^2)+g (z^2)
    rw [E]
    ring

/-- The explicit branch closure used when the measured matter pulse
is absent near each flat cap centre. Subtracting its area mean leaves
a locally constant physical forcing. -/
theorem pillowcase_local_poisson_descends_constant_germ (u rhs : ℂ→ℝ) (c : ℝ)
    (U : ContDiffAt ℝ 2 u 0)
    (IE : ∀ᶠ z in 𝓝 (0:ℂ), u (-z)=u z)
    (UE : Δ u =ᶠ[𝓝 (0:ℂ)] pillowLiftDensity rhs)
    (RE : ∀ᶠ w in 𝓝 (0:ℂ), rhs w=c) :
    ∃ h : ℂ→ℝ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h 0 ∧
      (Δ h =ᶠ[𝓝 (0:ℂ)] rhs) ∧ (u =ᶠ[𝓝 (0:ℂ)] h ∘ pillowSquare) := by
  apply pillowcase_local_poisson_descends_with_particular u rhs (pillowConstantParticular c)
    U (pillow_constant_particular_smooth c).contDiffAt IE UE
  exact RE.mono fun w W=>(pillow_constant_particular_laplacian c w).trans W.symm

#print axioms pillow_normSq_laplacian
#print axioms pillow_constant_particular_smooth
#print axioms pillow_constant_particular_laplacian
#print axioms pillowcase_local_poisson_descends_with_particular
#print axioms pillowcase_local_poisson_descends_constant_germ
end
end SAQG.Full.Gravity.ProductScreen
