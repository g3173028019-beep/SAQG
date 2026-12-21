import Causal.Refinement
import Causal.SourceHeightDividedDefect

/-! An algebraic bound for TeX 3745–3746 on the true measured height
family. Exact three-point curvature factors telescope against cubic
width. This also avoids needing a uniform expansion of the unreduced
pole integral, and is independent of the full derivative proof. -/
namespace SAQG.Causal
open SAQG.Sixth.CutGluing
open scoped Topology
noncomputable section
set_option maxHeartbeats 280000

def refinementDividedDefectBound (C a E Z : ℝ) : ℝ :=
  C*a^2*defectWeight E Z (9*a) (9*a) (9*a)/E^6

private theorem actual_defect_weight_nonnegative {E Z u v w : ℝ}
    (hE : 0≤E) (hZ : 0≤Z) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) :
    0≤defectWeight E Z u v w := by
  unfold defectWeight
  positivity

private theorem actual_defect_weight_upper {E Z u v w a : ℝ}
    (hE : 0≤E) (hZ : 0≤Z) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (U : u≤a) (V : v≤a) (W : w≤a) :
    defectWeight E Z u v w≤defectWeight E Z a a a := by
  have a0 := hu.trans U
  have Q : u+v+w≤a+a+a := add_le_add (add_le_add U V) W
  have uv := mul_le_mul U V hv a0
  have uw := mul_le_mul U W hw a0
  have vw := mul_le_mul V W hw a0
  have q2 : u*v+u*w+v*w≤a*a+a*a+a*a := add_le_add (add_le_add uv uw) vw
  have q3 : u*v*w≤a*a*a := mul_le_mul uv W (by positivity) (mul_nonneg a0 a0)
  unfold defectWeight
  exact add_le_add
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left Q (by positivity)))
      (mul_le_mul_of_nonneg_left q2 (by positivity))) (by nlinarith)

theorem actual_source_divided_defect_bounds {C a E Z x b y : ℝ}
    (hC : 0<C) (ha : 0<a) (hE : 0<E) (hZ : 0<Z) (X : 1≤x) (U : x≤b) (V : b≤y) (Y : y≤3) :
    let e := rawInterval C a E Z x b+rawInterval C a E Z b y-rawInterval C a E Z x y
    0≤e ∧ e≤refinementDividedDefectBound C a E Z*(b-x)*(y-b)*(y-x) := by
  have hx : 0<x := lt_of_lt_of_le (by norm_num) X
  have hb := hx.trans_le U
  have hy := hb.trans_le V
  let u := a*x*b
  let v := a*b*y
  let w := a*x*y
  have u0 : 0≤u := by unfold u; positivity
  have v0 : 0≤v := by unfold v; positivity
  have w0 : 0≤w := by unfold w; positivity
  have A (p q : ℝ) (P : 0≤p) (Q : 0≤q) (P' : p≤3) (Q' : q≤3) : a*p*q≤9*a := by
    have R : p*q≤9 := by
      calc
        p*q≤3*3 := mul_le_mul P' Q' Q (by norm_num : (0:ℝ)≤3)
        _=9 := by norm_num
    linarith [mul_le_mul_of_nonneg_left R ha.le]
  have D1 : u≤9*a := A x b hx.le hb.le (U.trans (V.trans Y)) (V.trans Y)
  have D2 : v≤9*a := A b y hb.le hy.le (V.trans Y) Y
  have D3 : w≤9*a := A x y hx.le hy.le (U.trans (V.trans Y)) Y
  have F := actual_defect_weight_upper hE.le hZ.le u0 v0 w0 D1 D2 D3
  have hDen : E^6≤(E+u)^2*(E+v)^2*(E+w)^2 := by
    have P (s : ℝ) (h : 0≤s) : E^2≤(E+s)^2 :=
      pow_le_pow_left₀ hE.le (le_add_of_nonneg_right h) 2
    have J := mul_le_mul (mul_le_mul (P u u0) (P v v0) (sq_nonneg _) (sq_nonneg _))
      (P w w0) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    convert J using 1
    ring
  have K0 : 0≤C*a^2*(b-x)*(y-b)*(y-x) := by
    have := sub_nonneg.2 U
    have := sub_nonneg.2 V
    have := sub_nonneg.2 (U.trans V)
    positivity
  have N0 : 0≤C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (9*a) (9*a) (9*a) :=
    mul_nonneg K0 (actual_defect_weight_nonnegative hE.le hZ.le (by positivity) (by positivity) (by positivity))
  dsimp only
  rw [exact_source_three_cut_defect_factor hx hb hy ha hE]
  refine ⟨div_nonneg (mul_nonneg K0 (actual_defect_weight_nonnegative hE.le hZ.le u0 v0 w0)) (by positivity),?_⟩
  calc
    _ ≤ C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (9*a) (9*a) (9*a)/
        ((E+u)^2*(E+v)^2*(E+w)^2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left F K0) (by positivity)
    _ ≤ C*a^2*(b-x)*(y-b)*(y-x)*defectWeight E Z (9*a) (9*a) (9*a)/E^6 :=
      div_le_div_of_nonneg_left N0 (pow_pos hE _) hDen
    _ = _ := by unfold refinementDividedDefectBound; ring

private theorem actual_divided_defect_bound_nonnegative {C a E Z : ℝ}
    (hC : 0<C) (ha : 0<a) (hE : 0<E) (hZ : 0<Z) :
    0≤refinementDividedDefectBound C a E Z := by
  unfold refinementDividedDefectBound
  exact div_nonneg (mul_nonneg (mul_nonneg hC.le (sq_nonneg _))
    (actual_defect_weight_nonnegative hE.le hZ.le (by positivity) (by positivity) (by positivity))) (pow_nonneg hE.le _)

theorem source_partition_cubic_excess_bound {C a E Z x y : ℝ}
    (hC : 0<C) (ha : 0<a) (hE : 0<E) (hZ : 0<Z) (X : 1≤x) (Y : y≤3) (P : TimePartition x y) :
    let e := P.total C a E Z-rawInterval C a E Z x y
    0≤e ∧ e≤refinementDividedDefectBound C a E Z*(y-x)^3/3 := by
  let K := refinementDividedDefectBound C a E Z
  have K0 := actual_divided_defect_bound_nonnegative hC ha hE hZ
  induction P with
  | same p => simp [TimePartition.total,rawInterval]
  | @step x b y W P ih =>
    have Q := actual_source_divided_defect_bounds hC ha hE hZ X W P.increases Y
    have J := ih (X.trans W) Y
    simp only [TimePartition.total]
    have E : rawInterval C a E Z x b+P.total C a E Z-rawInterval C a E Z x y =
      (rawInterval C a E Z x b+rawInterval C a E Z b y-rawInterval C a E Z x y)+
      (P.total C a E Z-rawInterval C a E Z b y) := by ring
    rw [E]
    refine ⟨add_nonneg Q.1 J.1,?_⟩
    calc
      _ ≤ K*(b-x)*(y-b)*(y-x)+K*(y-b)^3/3 := add_le_add Q.2 J.2
      _ = K*(y-x)^3/3-K*(b-x)^3/3 := by ring
      _ ≤ _ := sub_le_self _ (div_nonneg (mul_nonneg K0 (pow_nonneg (sub_nonneg.2 W) _)) (by norm_num))

theorem actual_source_single_step_algebraic_cubic {C a E Z x y : ℝ}
    (hC : 0<C) (ha : 0<a) (hE : 0<E) (hZ : 0<Z) (X : 1≤x) (W : x≤y) (Y : y≤3) :
    let e := refinedInterval C a E Z x y-rawInterval C a E Z x y
    0≤e ∧ e≤refinementDividedDefectBound C a E Z*(y-x)^3/3 := by
  let T := refinedInterval C a E Z x y
  let r := rawInterval C a E Z x y
  let M := refinementDividedDefectBound C a E Z*(y-x)^3/3
  have hx : 0<x := lt_of_lt_of_le (by norm_num) X
  change 0≤T-r ∧ T-r≤M
  constructor
  · by_contra! H
    let ε := (r-T)/2
    have e0 : 0<ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,J⟩ := refinement_converges (C:=C) (Z:=Z) ha hE hx W e0
    obtain ⟨P,F⟩ := TimePartition.exists_fine W hδ
    have A := (abs_lt.mp (J P F)).2
    have B := (source_partition_cubic_excess_bound hC ha hE hZ X Y P).1
    change P.total C a E Z-T<ε at A
    change 0≤P.total C a E Z-r at B
    dsimp [ε] at A
    linarith
  · by_contra! H
    let ε := (T-r-M)/2
    have e0 : 0<ε := by dsimp [ε]; linarith
    obtain ⟨δ,hδ,J⟩ := refinement_converges (C:=C) (Z:=Z) ha hE hx W e0
    obtain ⟨P,F⟩ := TimePartition.exists_fine W hδ
    have A := (abs_lt.mp (J P F)).1
    have B := (source_partition_cubic_excess_bound hC ha hE hZ X Y P).2
    change -ε<P.total C a E Z-T at A
    change P.total C a E Z-r≤M at B
    dsimp [ε] at A
    linarith

theorem actual_source_compact_algebraic_mesh_squared {C a E Z x y δ : ℝ}
    (hC : 0<C) (ha : 0<a) (hE : 0<E) (hZ : 0<Z)
    (X : 1≤x) (Y : y≤3) (P : TimePartition x y) (F : P.fine δ) :
    let e := refinedInterval C a E Z x y-P.total C a E Z
    0≤e ∧ e≤refinementDividedDefectBound C a E Z*(y-x)*δ^2/3 := by
  let M := refinementDividedDefectBound C a E Z
  have M0 := actual_divided_defect_bound_nonnegative hC ha hE hZ
  induction P with
  | same p => simp [TimePartition.total,refinedInterval]
  | @step x q y W R ih =>
    have Yq := R.increases.trans Y
    have Xq := X.trans W
    have hx : 0<x := lt_of_lt_of_le (by norm_num) X
    have K := actual_source_single_step_algebraic_cubic hC ha hE hZ X W Yq
    have D := ih Xq Y F.2
    have g : 0≤q-x := sub_nonneg.2 W
    have f : q-x<δ := F.1
    have Sq : (q-x)^2≤δ^2 := pow_le_pow_left₀ g f.le 2
    have M0' : 0≤M := M0
    have U : M*(q-x)^3/3≤M*(q-x)*δ^2/3 := by
      have I := mul_le_mul_of_nonneg_left Sq (mul_nonneg M0' g)
      nlinarith
    simp only [TimePartition.total]
    rw [← refined_adds ha hE hx (hx.trans_le W) (hx.trans_le (W.trans R.increases))]
    have E : refinedInterval C a E Z x q+refinedInterval C a E Z q y-
        (rawInterval C a E Z x q+R.total C a E Z)=
        (refinedInterval C a E Z x q-rawInterval C a E Z x q)+
          (refinedInterval C a E Z q y-R.total C a E Z) := by ring
    rw [E]
    refine ⟨add_nonneg K.1 D.1,?_⟩
    have J := add_le_add (K.2.trans U) D.2
    calc
      _ ≤ M*(q-x)*δ^2/3+M*(y-q)*δ^2/3 := J
      _ = _ := by ring

#print axioms exact_source_three_cut_defect_factor
#print axioms actual_source_single_step_algebraic_cubic
#print axioms actual_source_compact_algebraic_mesh_squared
end
end SAQG.Causal
