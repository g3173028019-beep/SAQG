import Gravity.MaterialNashTorusRapid
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Actual scalar torus convolution and one-low/one-high tame product
bound on the all-degree Fourier grading. Constants do not depend on
the fields. No Fréchet composition or nonlinear inverse is asserted. -/
noncomputable section
open Finset Function MeasureTheory UnitAddTorus
open scoped BigOperators Topology ContDiff
namespace SAQG.Sections.Gravity.MaterialNash
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option linter.unusedSectionVars false

local instance nashProductCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nashProductCircleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "T" => Torus ι
local notation "W" => Wave ι

private theorem coeffLin_sup_bound (n : W) (f : C(T,ℂ)) : ‖coeffLin n f‖≤‖f‖ := by
  change ‖∫ z, mFourier (-n) z • f z‖ ≤ _
  have C : (∫ z, ‖mFourier (-n) z • f z‖)=(∫ z,‖f z‖) := by
    apply integral_congr_ae
    filter_upwards with z
    have B : ‖mFourier (-n) z‖=1 := by simp [mFourier,Circle.norm_coe]
    rw [norm_smul,B,one_mul]
  refine ((norm_integral_le_integral_norm _).trans_eq C).trans ?_
  calc
    _ ≤ ∫ _ : T, ‖f‖ :=
      integral_mono ((f.continuous.norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) f.norm_coe_le_norm
    _ = _ := by simp

def coeffCLM (n : W) : C(T,ℂ)→L[ℂ]ℂ :=
  (coeffLin n).mkContinuous 1 (fun f => by simpa only [one_mul] using coeffLin_sup_bound n f)

private def fourierModeTerm (f : C(T,ℂ)) (n : W) : C(T,ℂ) := coeffLin n f • mFourier n

private theorem fourierModeTerm_norm (f : C(T,ℂ)) (n : W) :
    ‖fourierModeTerm f n‖=‖coeffLin n f‖ := by
  rw [fourierModeTerm,norm_smul,mFourier_norm,mul_one]

private theorem torusRapid_zero (f : C(T,ℂ)) (R : TorusRapid f) :
    Summable (fun n : W=>‖coeffLin n f‖) := by
  have H := R 0
  change Summable (fun n : W=>torusGradeTerm 0 f n) at H
  simpa only [torusGradeTerm,pow_zero,one_mul] using H

private theorem fourierModeTerm_product (f g : C(T,ℂ)) (a b : W) :
    fourierModeTerm f a * fourierModeTerm g b =
      (coeffLin a f * coeffLin b g) • mFourier (a+b) := by
  ext x
  change (coeffLin a f • mFourier a x) * (coeffLin b g • mFourier b x) =
    (coeffLin a f * coeffLin b g) • mFourier (a+b) x
  rw [mFourier_add,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

def torusConvolutionCell (f g : C(T,ℂ)) (n : W) (p : W×W) : ℂ :=
  if n=p.1+p.2 then coeffLin p.1 f * coeffLin p.2 g else 0

theorem actual_torus_product_convolution (f g : C(T,ℂ)) (F : TorusRapid f) (G : TorusRapid g)
    (n : W) : coeffLin n (f*g) = ∑' p : W×W, torusConvolutionCell f g n p := by
  have fs : Summable (fun k : W=>‖fourierModeTerm f k‖) := by
    simpa only [fourierModeTerm_norm] using torusRapid_zero f F
  have gs : Summable (fun k : W=>‖fourierModeTerm g k‖) := by
    simpa only [fourierModeTerm_norm] using torusRapid_zero g G
  have fsum : (∑' n : W, fourierModeTerm f n)=f :=
    (UnitAddTorus.hasSum_mFourier_series_of_summable (f:=f) (torusRapid_zero f F).of_norm).tsum_eq
  have gsum : (∑' n : W, fourierModeTerm g n)=g :=
    (UnitAddTorus.hasSum_mFourier_series_of_summable (f:=g) (torusRapid_zero g G).of_norm).tsum_eq
  have M : f*g=∑' p : W×W, fourierModeTerm f p.1 * fourierModeTerm g p.2 := by
    nth_rw 1 [← fsum,← gsum]
    exact tsum_mul_tsum_of_summable_norm fs gs
  rw [M]
  change coeffCLM n (∑' p : W×W, fourierModeTerm f p.1 * fourierModeTerm g p.2) = _
  rw [(coeffCLM n).map_tsum (summable_mul_of_summable_norm fs gs)]
  apply tsum_congr
  intro p
  change coeffLin n (fourierModeTerm f p.1 * fourierModeTerm g p.2) = _
  rw [fourierModeTerm_product,map_smul,coeffLin_basis]
  unfold torusConvolutionCell
  split <;> simp

private theorem waveWeight_add_le (a b : W) :
    waveWeight (a+b) ≤ waveWeight a + waveWeight b := by
  have L : waveOrder (a+b)≤waveOrder a+waveOrder b := by
    unfold waveOrder
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _=>Int.natAbs_add_le _ _
  have L' : (waveOrder (a+b):ℝ)≤(waveOrder a:ℝ)+(waveOrder b:ℝ) := by exact_mod_cast L
  unfold waveWeight
  linarith

private theorem waveWeight_tame_power (a b : W) (k : ℕ) :
    waveWeight (a+b)^k ≤ (2:ℝ)^k*(waveWeight a^k+waveWeight b^k) := by
  have D : waveWeight (a+b) ≤ 2*max (waveWeight a) (waveWeight b) := by
    refine (waveWeight_add_le a b).trans ?_
    linarith [le_max_left (waveWeight a) (waveWeight b),le_max_right (waveWeight a) (waveWeight b)]
  apply (pow_le_pow_left₀ (waveWeight_pos _).le D _).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (waveWeight a) (waveWeight b) with H|H
  · rw [max_eq_right H]
    exact le_add_of_nonneg_left (pow_nonneg (waveWeight_pos _).le _)
  · rw [max_eq_left H]
    exact le_add_of_nonneg_right (pow_nonneg (waveWeight_pos _).le _)

private def weightedPair (k : ℕ) (f g : C(T,ℂ)) (p : W×W) : ℝ :=
  waveWeight (p.1+p.2)^k*(‖coeffLin p.1 f‖*‖coeffLin p.2 g‖)

private def tamePair (k : ℕ) (f g : C(T,ℂ)) (p : W×W) : ℝ :=
  (2:ℝ)^k*(torusGradeTerm k f p.1*torusGradeTerm 0 g p.2+
    torusGradeTerm 0 f p.1*torusGradeTerm k g p.2)

private theorem weightedPair_nonneg (k : ℕ) (f g : C(T,ℂ)) (p : W×W) :
    0≤weightedPair k f g p := by unfold weightedPair; positivity [waveWeight_pos (p.1+p.2)]

private theorem weightedPair_tame (k : ℕ) (f g : C(T,ℂ)) (p : W×W) :
    weightedPair k f g p≤tamePair k f g p := by
  refine (mul_le_mul_of_nonneg_right (waveWeight_tame_power p.1 p.2 k) (by positivity)).trans_eq ?_
  simp only [tamePair,torusGradeTerm,pow_zero,one_mul]
  ring

private theorem tamePair_summable (k : ℕ) (f g : C(T,ℂ)) (F : TorusRapid f) (G : TorusRapid g) :
    Summable (tamePair k f g) :=
  (((F k).mul_of_nonneg (G 0) (torusGradeTerm_nonneg _ _) (torusGradeTerm_nonneg _ _)).add
    ((F 0).mul_of_nonneg (G k) (torusGradeTerm_nonneg _ _) (torusGradeTerm_nonneg _ _))).mul_left _

private theorem tamePair_total (k : ℕ) (f g : C(T,ℂ)) (F : TorusRapid f) (G : TorusRapid g) :
    (∑' p, tamePair k f g p) =
      (2:ℝ)^k*(torusGrade k f*torusGrade 0 g+torusGrade 0 f*torusGrade k g) := by
  have NormS (h : C(T,ℂ)) (U : TorusRapid h) (r : ℕ) :
      Summable (fun n : W => ‖torusGradeTerm r h n‖) := by
    simp only [Real.norm_of_nonneg (torusGradeTerm_nonneg _ _ _)]
    exact U r
  unfold tamePair torusGrade
  rw [tsum_mul_left,
    (((F k).mul_of_nonneg (G 0) (torusGradeTerm_nonneg _ _) (torusGradeTerm_nonneg _ _)).tsum_add
      ((F 0).mul_of_nonneg (G k) (torusGradeTerm_nonneg _ _) (torusGradeTerm_nonneg _ _))),
    ← tsum_mul_tsum_of_summable_norm (NormS f F k) (NormS g G 0),
    ← tsum_mul_tsum_of_summable_norm (NormS f F 0) (NormS g G k)]


private def weightedCell (k : ℕ) (f g : C(T,ℂ)) (p : W×W) (n : W) : ℝ :=
  if n=p.1+p.2 then weightedPair k f g p else 0

private theorem weightedCell_nonneg (k : ℕ) (f g : C(T,ℂ)) (p : W×W) (n : W) :
    0≤weightedCell k f g p n := by
  unfold weightedCell
  split
  · exact weightedPair_nonneg _ _ _ _
  · exact le_rfl

theorem actual_torus_tame_product (k : ℕ) (f g : C(T,ℂ)) (F : TorusRapid f) (G : TorusRapid g) :
    Summable (torusGradeTerm k (f*g)) ∧
    torusGrade k (f*g) ≤ (2:ℝ)^k*
      (torusGrade k f*torusGrade 0 g+torusGrade 0 f*torusGrade k g) := by
  let L := fun q : (W×W)×W => weightedCell k f g q.1 q.2
  have Col (p : W×W) : HasSum (fun n : W => weightedCell k f g p n) (weightedPair k f g p) :=
    hasSum_ite_eq (p.1+p.2) _
  have P : Summable (weightedPair k f g) :=
    (tamePair_summable k f g F G).of_nonneg_of_le (weightedPair_nonneg k f g) (weightedPair_tame k f g)
  have M : Summable L := (summable_prod_of_nonneg
    (fun q => weightedCell_nonneg k f g q.1 q.2)).2 ⟨fun p=>(Col p).summable,by
      change Summable (fun p => ∑' n, weightedCell k f g p n)
      simp_rw [(Col _).tsum_eq]
      exact P⟩
  have rows := (summable_prod_of_nonneg (f:=fun q : W×(W×W)=>L (q.2,q.1))
    (fun q=>weightedCell_nonneg k f g q.2 q.1)).1 M.prod_symm
  have B (n : W) : torusGradeTerm k (f*g) n ≤ ∑' p, weightedCell k f g p n := by
    have P₀ := (torusRapid_zero f F).mul_of_nonneg (torusRapid_zero g G)
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
    have H : Summable (fun p : W×W=>‖torusConvolutionCell f g n p‖) :=
      P₀.of_nonneg_of_le (fun _=>norm_nonneg _) (fun p => by
        unfold torusConvolutionCell
        split
        · rw [norm_mul]
        · rw [norm_zero]; positivity)
    unfold torusGradeTerm
    rw [actual_torus_product_convolution f g F G n]
    apply (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm H)
      (pow_nonneg (waveWeight_pos n).le _)).trans_eq
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    unfold weightedCell torusConvolutionCell
    split
    · rename_i e
      rw [norm_mul,weightedPair,e]
    · rw [norm_zero,mul_zero]
  have S : Summable (torusGradeTerm k (f*g)) :=
    rows.2.of_nonneg_of_le (torusGradeTerm_nonneg _ _) B
  refine ⟨S,?_⟩
  unfold torusGrade
  calc
    _ ≤ ∑' n,∑' p, weightedCell k f g p n := S.tsum_le_tsum B rows.2
    _ = ∑' p,∑' n, weightedCell k f g p n := M.tsum_comm
    _ = ∑' p, weightedPair k f g p := tsum_congr fun p => (Col p).tsum_eq
    _ ≤ ∑' p, tamePair k f g p := P.tsum_le_tsum (weightedPair_tame k f g) (tamePair_summable k f g F G)
    _ = _ := tamePair_total k f g F G

theorem actual_smooth_torus_tame_product {d : ℕ}
    (k : ℕ) (f g : C(Torus (Fin (d+1)),ℂ))
    (F : ContDiff ℝ ∞ (torusLift f)) (G : ContDiff ℝ ∞ (torusLift g)) :
    torusGrade k (f*g) ≤ (2:ℝ)^k*
      (torusGrade k f*torusGrade 0 g+torusGrade 0 f*torusGrade k g) :=
  (actual_torus_tame_product k f g (actual_classical_torus_has_all_spectral_grades f F)
    (actual_classical_torus_has_all_spectral_grades g G)).2

end SAQG.Sections.Gravity.MaterialNash

#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_product_convolution
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_torus_tame_product
#print axioms SAQG.Sections.Gravity.MaterialNash.actual_smooth_torus_tame_product
