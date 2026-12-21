import Causal.SourceHeightAlgebraicMeshBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! TeX 3741–3744: exact leading local excess from the divided
three-cut defect, with a compact uniform fourth-order remainder.
The proof never expands or exchanges the unreduced length integral. -/
namespace SAQG.Causal
open SAQG.Sixth.CutGluing Set
noncomputable section
set_option maxHeartbeats 450000

def heightDividedKernel (C a E Z : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  C*a^2*defectWeight E Z (a*z.1*z.2.1) (a*z.2.1*z.2.2) (a*z.1*z.2.2) /
    ((E+a*z.1*z.2.1)^2*(E+a*z.2.1*z.2.2)^2*(E+a*z.1*z.2.2)^2)

def heightCubicCoefficient (C a E Z p : ℝ) : ℝ :=
  C*a^2*(Z+a*p^2)/(E+a*p^2)^4

theorem heightDividedKernel_diagonal {C a E Z p : ℝ} (ha : 0<a) (hE : 0<E) :
    heightDividedKernel C a E Z (p,p,p)=3*heightCubicCoefficient C a E Z p := by
  have P : 0<E+a*p^2 := add_pos_of_pos_of_nonneg hE (mul_nonneg ha.le (sq_nonneg _))
  unfold heightDividedKernel heightCubicCoefficient
  dsimp only
  rw [show a*p*p=a*p^2 by ring]
  have H : defectWeight E Z (a*p^2) (a*p^2) (a*p^2) =
      3*(E+a*p^2)^2*(Z+a*p^2) := by unfold defectWeight; ring
  rw [H]
  field_simp [P.ne']

private theorem height_kernel_uniform_derivative_bound {C a E Z : ℝ} (ha : 0<a) (hE : 0<E) :
    ∃ L : ℝ, 0≤L ∧ ∀ (p q : ℝ × ℝ × ℝ),
      p ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) →
      q ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) →
      |heightDividedKernel C a E Z q-heightDividedKernel C a E Z p|≤L*dist q p := by
  let O : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ (Ioi 0 ×ˢ Ioi 0)
  let B : Set (ℝ × ℝ × ℝ) := Icc 1 3 ×ˢ (Icc 1 3 ×ˢ Icc 1 3)
  let f := heightDividedKernel C a E Z
  have o : IsOpen O := isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)
  have cb : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have vb : Convex ℝ B := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have sub : B⊆O := by
    intro z hz
    exact ⟨lt_of_lt_of_le (show (0:ℝ)<1 by norm_num) hz.1.1,lt_of_lt_of_le (show (0:ℝ)<1 by norm_num) hz.2.1.1,
      lt_of_lt_of_le (show (0:ℝ)<1 by norm_num) hz.2.2.1⟩
  let N : ℝ × ℝ × ℝ → ℝ := fun z =>
    C*a^2*defectWeight E Z (a*z.1*z.2.1) (a*z.2.1*z.2.2) (a*z.1*z.2.2)
  let D : ℝ × ℝ × ℝ → ℝ := fun z =>
    (E+a*z.1*z.2.1)^2*(E+a*z.2.1*z.2.2)^2*(E+a*z.1*z.2.2)^2
  have hn : ContDiff ℝ 1 N := by unfold N defectWeight; fun_prop
  have hd : ContDiff ℝ 1 D := by unfold D; fun_prop
  have hdn (z : ℝ × ℝ × ℝ) (hz : z∈O) : D z≠0 := by
    have h0 : 0<z.1 := hz.1
    have h1 : 0<z.2.1 := hz.2.1
    have h2 : 0<z.2.2 := hz.2.2
    unfold D
    positivity
  have hf : ContDiffOn ℝ 1 f O := hn.contDiffOn.div hd.contDiffOn hdn
  have hc : ContinuousOn (fun z => ‖fderiv ℝ f z‖) B :=
    (hf.continuousOn_fderiv_of_isOpen o le_rfl).norm.mono sub
  obtain ⟨M,Mb⟩ := cb.bddAbove_image hc
  refine ⟨max M 0,le_max_right _ _,fun p q hp hq => ?_⟩
  have G : ∀ z∈B, DifferentiableAt ℝ f z := fun z hz =>
    ((hf z (sub hz)).contDiffAt (o.mem_nhds (sub hz))).differentiableAt (by norm_num)
  have J : ∀ z∈B, ‖fderiv ℝ f z‖ ≤ max M 0 :=
    fun z hz => (Mb (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  change |f q-f p| ≤ max M 0 * dist q p
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact vb.norm_image_sub_le_of_norm_fderiv_le G J hp hq

private theorem height_kernel_near_left {C a E Z L p x b y r : ℝ}
    (bound : ∀ (u v : ℝ × ℝ × ℝ),
      u ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) →
      v ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) →
      |heightDividedKernel C a E Z v-heightDividedKernel C a E Z u|≤L*dist v u)
    (L0 : 0≤L) (P : 1≤p) (X : p≤x) (U : x≤b) (V : b≤y) (Y : y≤r) (R : r≤3) :
    |heightDividedKernel C a E Z (x,b,y)-heightDividedKernel C a E Z (p,p,p)|
      ≤ L*(r-p) := by
  have pb := X.trans U
  have py := pb.trans V
  have pr := py.trans Y
  have p3 := pr.trans R
  have Hp : (p,p,p) ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) :=
    ⟨⟨P,p3⟩,⟨P,p3⟩,⟨P,p3⟩⟩
  have J : (x,b,y) ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) :=
    ⟨⟨P.trans X, (U.trans (V.trans Y)).trans R⟩,⟨P.trans pb,(V.trans Y).trans R⟩,
      ⟨P.trans py,Y.trans R⟩⟩
  apply (bound (p,p,p) (x,b,y) Hp J).trans
  apply mul_le_mul_of_nonneg_left _ L0
  simp only [Prod.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 X),
    abs_of_nonneg (sub_nonneg.2 pb),abs_of_nonneg (sub_nonneg.2 py),
    max_le_iff]
  constructor
  · linarith [U.trans (V.trans Y)]
  · exact ⟨by linarith [V.trans Y],by linarith⟩

private def TimePartition.cubes : {x y : ℝ} → TimePartition x y → ℝ
  | _, _, .same _ => 0
  | x, _, @TimePartition.step _ b _ _ T => (b-x)^3+T.cubes

private theorem partition_cubes_fine {x y δ : ℝ} (P : TimePartition x y) (W : P.fine δ) :
    0≤P.cubes ∧ P.cubes≤δ^2*(y-x) := by
  induction P with
  | same => simp [TimePartition.cubes]
  | @step x b y U R ih =>
    have W1 : b-x < δ := W.1
    have g : 0≤b-x := sub_nonneg.2 U
    have J := ih W.2
    have Q := pow_le_pow_left₀ g W1.le 2
    have H : (b-x)^3≤δ^2*(b-x) := by
      have h := mul_le_mul_of_nonneg_right Q g
      nlinarith
    simp only [TimePartition.cubes]
    refine ⟨add_nonneg (pow_nonneg g _) J.1,?_⟩
    calc
      _ ≤ δ^2*(b-x)+δ^2*(y-b) := add_le_add H J.2
      _ = _ := by ring

private theorem partition_local_divided_excess {C a E Z L p r : ℝ}
    (ha : 0<a) (hE : 0<E) (L0 : 0≤L) (P : 1≤p) (R : r≤3)
    (bound : ∀ (u v : ℝ × ℝ × ℝ),
      u ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) →
      v ∈ Icc (1:ℝ) 3 ×ˢ (Icc (1:ℝ) 3 ×ˢ Icc (1:ℝ) 3) →
      |heightDividedKernel C a E Z v-heightDividedKernel C a E Z u|≤L*dist v u)
    {x y : ℝ} (T : TimePartition x y) (X : p≤x) (Y : y≤r) :
    |T.total C a E Z-rawInterval C a E Z x y -
      heightCubicCoefficient C a E Z p*((y-x)^3-T.cubes)|≤L*(r-p)*(y-x)^3/3 := by
  let k := heightCubicCoefficient C a E Z p
  induction T with
  | same q => simp [TimePartition.total,TimePartition.cubes,rawInterval]
  | @step x b y W T ih =>
    have hx : 0<x := (show (0:ℝ)<1 by norm_num).trans_le (P.trans X)
    have hb := hx.trans_le W
    have V := T.increases
    have hy := hb.trans_le V
    let e := rawInterval C a E Z x b+rawInterval C a E Z b y-rawInterval C a E Z x y
    have local_eq : e=heightDividedKernel C a E Z (x,b,y)*((b-x)*(y-b)*(y-x)) := by
      dsimp only [e,heightDividedKernel]
      rw [exact_source_three_cut_defect_factor hx hb hy ha hE]
      simp only [div_eq_mul_inv]
      ring
    have g1 : 0≤b-x := sub_nonneg.2 W
    have g2 : 0≤y-b := sub_nonneg.2 V
    have g3 : 0≤y-x := sub_nonneg.2 (W.trans V)
    have Q : |e-3*k*((b-x)*(y-b)*(y-x))|≤L*(r-p)*((b-x)*(y-b)*(y-x)) := by
      rw [local_eq, ← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(b-x)*(y-b)*(y-x))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← heightDividedKernel_diagonal (C:=C) (Z:=Z) (p:=p) ha hE]
      exact height_kernel_near_left bound L0 P X W V Y R
    have A := ih (X.trans W) Y
    simp only [TimePartition.total,TimePartition.cubes]
    have F : rawInterval C a E Z x b+T.total C a E Z-rawInterval C a E Z x y -
        k*((y-x)^3-((b-x)^3+T.cubes)) =
        (e-3*k*((b-x)*(y-b)*(y-x)))+
        (T.total C a E Z-rawInterval C a E Z b y-k*((y-b)^3-T.cubes)) := by
      unfold e
      ring
    change |rawInterval C a E Z x b+T.total C a E Z-rawInterval C a E Z x y -
      k*((y-x)^3-((b-x)^3+T.cubes))|≤_
    rw [F]
    refine (abs_add_le _ _).trans ((add_le_add Q A).trans ?_)
    have H : 0≤L*(r-p)*(b-x)^3/3 := by
      have : 0≤r-p := sub_nonneg.2 (X.trans (W.trans (V.trans Y)))
      positivity
    calc
      _ = L*(r-p)*(y-x)^3/3-L*(r-p)*(b-x)^3/3 := by ring
      _ ≤ _ := sub_le_self _ H

/-- A single finite constant is valid on all positive-height subintervals
of the registered compact window, including its closed endpoints. -/
theorem actual_source_height_cubic_coefficient_and_quartic {C a E Z : ℝ}
    (ha : 0<a) (hE : 0<E) : ∃ M : ℝ, 0≤M ∧ ∀ {p y : ℝ},
    1≤p → p≤y → y≤3 →
    |refinedInterval C a E Z p y-rawInterval C a E Z p y-
      heightCubicCoefficient C a E Z p*(y-p)^3|≤M*(y-p)^4 := by
  obtain ⟨L,L0,LB⟩ := height_kernel_uniform_derivative_bound (C:=C) (Z:=Z) ha hE
  refine ⟨L/3,by positivity,?_⟩
  intro p y P W Y
  let T := refinedInterval C a E Z p y
  let r := rawInterval C a E Z p y
  let k := heightCubicCoefficient C a E Z p
  let M := L/3*(y-p)^4
  change |T-r-k*(y-p)^3|≤M
  by_contra! H
  let ε := (|T-r-k*(y-p)^3|-M)/3
  have e0 : 0<ε := by dsimp [ε]; linarith
  have hp : 0<p := (show (0:ℝ)<1 by norm_num).trans_le P
  obtain ⟨d,d0,conv⟩ := refinement_converges (C:=C) (Z:=Z) ha hE hp W e0
  let U := |k| * (y-p)
  have u0 : 0≤U := mul_nonneg (abs_nonneg _) (sub_nonneg.2 W)
  let s := min d (min 1 (ε/(U+1)))
  have G : 0<U+1 := by linarith
  have s0 : 0<s := lt_min d0 (lt_min (by norm_num) (div_pos e0 G))
  obtain ⟨B,Bf⟩ := TimePartition.exists_fine W s0
  have mono {x z h j : ℝ} (A : TimePartition x z) (F : A.fine h) (K : h≤j) : A.fine j := by
    induction A with
    | same => trivial
    | step _ _ ih => exact ⟨F.1.trans_le K,ih F.2⟩
  have lim := (conv B (mono B Bf (min_le_left _ _))).le
  have cq := partition_cubes_fine B Bf
  have Hs : s≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have Hε : s≤ε/(U+1) := (min_le_right _ _).trans (min_le_right _ _)
  have square : s^2≤s := by nlinarith [mul_nonneg s0.le (sub_nonneg.2 Hs)]
  have eB : |k*B.cubes|≤ε := by
    rw [abs_mul,abs_of_nonneg cq.1]
    calc
      _ ≤ |k| * (s^2*(y-p)) := mul_le_mul_of_nonneg_left cq.2 (abs_nonneg _)
      _ = U*s^2 := by unfold U; ring
      _ ≤ U*s := mul_le_mul_of_nonneg_left square u0
      _ ≤ (U+1)*s := mul_le_mul_of_nonneg_right (by linarith) s0.le
      _ ≤ ε := by
        have K := (le_div_iff₀ G).1 Hε
        linarith
  have A := partition_local_divided_excess ha hE L0 P Y LB B le_rfl le_rfl
  have A' : |B.total C a E Z-r-k*((y-p)^3-B.cubes)|≤M := by
    refine A.trans_eq ?_
    unfold M
    ring
  have lim' : |T-B.total C a E Z|≤ε := by rwa [abs_sub_comm]
  have decomp : T-r-k*(y-p)^3 =
      (T-B.total C a E Z)+(B.total C a E Z-r-k*((y-p)^3-B.cubes))+(- (k*B.cubes)) := by ring
  have fin : |T-r-k*(y-p)^3|≤ ε+M+ε := by
    rw [decomp]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add lim' A')) ?_)
    simpa only [abs_neg] using eB
  dsimp [ε] at fin
  linarith

#print axioms heightDividedKernel_diagonal
#print axioms actual_source_height_cubic_coefficient_and_quartic
end
end SAQG.Causal
