import Gravity.MaterialMarkRemainder

/-! Original §9 ll.2395–2419: literal p,q covectors of the actual local
mark and exact two-axis compensator. The second branch has no derivative
cost from P, as PY vanishes identically on the tested regular germ. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Set
open scoped Topology
namespace SAQG.Sections.Gravity.MaterialMarkRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualMarkAxialDeterminant (M : E×E→ℝ) (z : ℝ→E×E)
    (Xt Xz : ℝ→E) (y : ℝ) : ℝ :=
  covectorP M (z y) (Xt y)*covectorQ M z y (Xz y) -
    covectorP M (z y) (Xz y)*covectorQ M z y (Xt y)

def actualMarkAxialDisplacement (M : E×E→ℝ) (z : ℝ→E×E)
    (Xt Xz : ℝ→E) (m : ℝ→ℝ) (y : ℝ) : E :=
  (-covectorP M (z y) (Xz y)*m y / actualMarkAxialDeterminant M z Xt Xz y) • Xt y +
    (covectorP M (z y) (Xt y)*m y / actualMarkAxialDeterminant M z Xt Xz y) • Xz y

private theorem axial_ordinary_rows (M : E×E→ℝ) (z : ℝ→E×E)
    (Xt Xz : ℝ→E) (m : ℝ→ℝ) (y : ℝ)
    (hne : actualMarkAxialDeterminant M z Xt Xz y≠0) :
    covectorP M (z y) (actualMarkAxialDisplacement M z Xt Xz m y)=0 ∧
      covectorQ M z y (actualMarkAxialDisplacement M z Xt Xz m y)=m y := by
  let a := covectorP M (z y) (Xt y)
  let b := covectorP M (z y) (Xz y)
  let c := covectorQ M z y (Xt y)
  let d := covectorQ M z y (Xz y)
  let D := actualMarkAxialDeterminant M z Xt Xz y
  have d0 : D=a*d-b*c := rfl
  constructor
  · unfold actualMarkAxialDisplacement
    rw [map_add,map_smul,map_smul]
    change (-b*m y/D)*a+(a*m y/D)*b=0
    field_simp [show D≠0 from hne]
    ring
  · unfold actualMarkAxialDisplacement
    rw [map_add,map_smul,map_smul]
    change (-b*m y/D)*c+(a*m y/D)*d=m y
    field_simp [show D≠0 from hne]
    rw [d0]
    ring

/-- An arbitrary differentiable local compact mark test m can be read
by an actual axial material displacement if the true p,q determinant
is nonzero throughout its germ. The germ of PY is zero, so its true
angular derivative vanishes. No abstract fixed p,q are substituted. -/
theorem original_actual_axial_mark_compensation
    (M : E×E→ℝ) (z : ℝ→E×E) (Xt Xz : ℝ→E) (m : ℝ→ℝ) (y : ℝ)
    (hne : ∀ᶠ w in 𝓝 y,actualMarkAxialDeterminant M z Xt Xz w≠0)
    (hP : DifferentiableAt ℝ (fun w=>covectorP M (z w)) y)
    (hA : DifferentiableAt ℝ (actualMarkAxialDisplacement M z Xt Xz m) y) :
    let A := actualMarkAxialDisplacement M z Xt Xz m
    (∀ᶠ w in 𝓝 y,covectorP M (z w) (A w)=0) ∧
      covectorS M (z y) (A y)+covectorP M (z y) (deriv A y)=m y := by
  intro A
  have P : (fun w=>covectorP M (z w) (A w)) =ᶠ[𝓝 y] (fun _=>0) :=
    hne.mono fun w hn=>(axial_ordinary_rows M z Xt Xz m w hn).1
  have Q := (axial_ordinary_rows M z Xt Xz m y hne.self_of_nhds).2
  refine ⟨P,?_⟩
  rw [linearized_angular_flux M z A y hP hA, P.deriv_eq,deriv_const]
  simpa only [add_zero] using Q

theorem original_actual_axial_mark_compensation_support
    (M : E×E→ℝ) (z : ℝ→E×E) (Xt Xz : ℝ→E) (m : ℝ→ℝ) :
    tsupport (actualMarkAxialDisplacement M z Xt Xz m)⊆tsupport m := by
  apply closure_minimal _ (isClosed_tsupport m)
  intro y hy
  by_contra hn
  exact hy (by simp [actualMarkAxialDisplacement,image_eq_zero_of_notMem_tsupport hn])

#print axioms original_actual_axial_mark_compensation
#print axioms original_actual_axial_mark_compensation_support
end SAQG.Sections.Gravity.MaterialMarkRemainder
