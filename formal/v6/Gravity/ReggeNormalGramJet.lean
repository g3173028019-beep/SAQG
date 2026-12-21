import Gravity.SignedGramAngle
import Gravity.PhysicalDevelopedTransport

/-! The intrinsic signed Gram angle has the actual developed ray/boost
jet on any strict non-null Lorentzian normal chart. At a background
orthogonal splitting the Schur correction starts at second order.
These facts let nonlinear shape branches be compared by first jets,
rather than requiring an external equality of deficit derivatives. -/
namespace SAQG.Sections.Gravity.ReggeInterpolation
open Set Filter MeasureTheory AffineStar SimplexStokes
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 900000

/-- Remove the two common hinge tangent components by the actual
two-dimensional Gram inverse. -/
def scalarSchur (A B C U V X Y Q : ℝ) : ℝ :=
  Q-(C*U*X-B*(U*Y+V*X)+A*V*Y)/(A*C-B^2)

theorem scalarSchur_first_deriv (A B C U V X Y Q : ℝ→ℝ)
    (A' B' C' U' V' X' Y' Q' : ℝ)
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) (hC : HasDerivAt C C' 0)
    (hU : HasDerivAt U U' 0) (hV : HasDerivAt V V' 0)
    (hX : HasDerivAt X X' 0) (hY : HasDerivAt Y Y' 0) (hQ : HasDerivAt Q Q' 0)
    (hU0 : U 0=0) (hV0 : V 0=0) (hX0 : X 0=0) (hY0 : Y 0=0)
    (hDet : A 0*C 0-(B 0)^2≠0) :
    HasDerivAt (fun t => scalarSchur (A t) (B t) (C t) (U t) (V t) (X t) (Y t) (Q t)) Q' 0 := by
  have hUX : HasDerivAt (fun t => U t*X t) 0 0 := by
    convert hU.mul hX using 1
    simp [hU0,hX0]
  have hUY : HasDerivAt (fun t => U t*Y t) 0 0 := by
    convert hU.mul hY using 1
    simp [hU0,hY0]
  have hVX : HasDerivAt (fun t => V t*X t) 0 0 := by
    convert hV.mul hX using 1
    simp [hV0,hX0]
  have hVY : HasDerivAt (fun t => V t*Y t) 0 0 := by
    convert hV.mul hY using 1
    simp [hV0,hY0]
  have hN : HasDerivAt (fun t => C t*(U t*X t)-B t*(U t*Y t+V t*X t)+A t*(V t*Y t)) 0 0 := by
    convert ((hC.mul hUX).sub (hB.mul (hUY.add hVX))).add (hA.mul hVY) using 1 <;>
      simp [Pi.add_apply,hU0,hV0,hX0,hY0]
  have hD := (hA.mul hC).sub (hB.pow 2)
  have hd : HasDerivAt (fun t => (C t*(U t*X t)-B t*(U t*Y t+V t*X t)+A t*(V t*Y t))/
    (A t*C t-(B t)^2)) 0 0 := by
    convert hN.div hD hDet using 1
    simp [hU0,hV0,hX0,hY0]
  convert hQ.sub hd using 1
  · funext t
    unfold scalarSchur
    congr 1
    congr 1
    ring
  · ring

def normalJetPath (j : NJet ℝ) (a : ℝ) : NVec ℝ :=
  addNV j.v (mulNV a j.dv)

def rayRate (j : NJet ℝ) : ℝ :=
  (j.v.axis*j.dv.time-j.v.time*j.dv.axis)/(eta j.v j.v)

theorem normalJetPath_zero (j : NJet ℝ) : normalJetPath j 0=j.v := by
  cases j with
  | mk v dv => rcases v with ⟨v0,v1⟩; simp [normalJetPath,addNV,mulNV]

theorem normalJetPath_axis (j : NJet ℝ) :
    HasDerivAt (fun a => (normalJetPath j a).axis) j.dv.axis 0 := by
  convert ((hasDerivAt_id (0:ℝ)).mul_const j.dv.axis).const_add j.v.axis using 1
  · funext a; rfl
  · simp

theorem normalJetPath_time (j : NJet ℝ) :
    HasDerivAt (fun a => (normalJetPath j a).time) j.dv.time 0 := by
  convert ((hasDerivAt_id (0:ℝ)).mul_const j.dv.time).const_add j.v.time using 1
  · funext a; rfl
  · simp

theorem rayRapidity_jet (j : NJet ℝ) (hs : 0<eta j.v j.v) :
    HasDerivAt (fun a => SignedGramAngle.rayRapidity (normalJetPath j a)) (rayRate j) 0 := by
  obtain ⟨hu,hv⟩ := SignedGramAngle.null_nonzero j.v hs
  have ha := normalJetPath_axis j
  have ht := normalJetPath_time j
  have hn : (normalJetPath j 0).axis-(normalJetPath j 0).time≠0 := by
    simpa only [normalJetPath_zero,SignedGramAngle.minusNull] using hv
  have hd := (ha.add ht).div (ha.sub ht) hn
  have hdiv : ((normalJetPath j 0).axis+(normalJetPath j 0).time)/
      ((normalJetPath j 0).axis-(normalJetPath j 0).time)≠0 := by
    apply div_ne_zero _ hn
    simpa only [normalJetPath_zero,SignedGramAngle.plusNull] using hu
  have hr := (hd.log hdiv).const_mul (1/2:ℝ)
  convert hr using 1
  · funext a
    rfl
  · unfold rayRate
    simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,normalJetPath_zero]
    have he : eta j.v j.v=(j.v.axis+j.v.time)*(j.v.axis-j.v.time) := by unfold eta; ring
    rw [he]
    change j.v.axis+j.v.time≠0 at hu
    change j.v.axis-j.v.time≠0 at hv
    field_simp [hu,hv]
    ring

theorem boostJet_rayRate (b : ℝ) (j : NJet ℝ) (hs : eta j.v j.v≠0) :
    rayRate (boostJet b j)=rayRate j+b := by
  simp only [rayRate,boostJet,addNV]
  field_simp [hs]
  unfold eta
  ring

theorem PlaneIncidence.rayRate_jump {P : PhysicalNormalPlane} (X : PlaneIncidence P)
    (p : Coord → EdgeMetric Coord) :
    rayRate (metricFrame (1/2) (P.metric X.after p) X.ray)-
      rayRate (metricFrame (1/2) (P.metric X.before p) X.ray)=X.transition p := by
  have ht := X.transition_matches p
  unfold matchesRay at ht
  rw [←ht,boostJet_rayRate]
  · ring
  · change eta X.ray X.ray≠0
    rw [X.ray_unit]
    norm_num

theorem gram_of_normalJetPath_derivative (u v : NJet ℝ) :
    HasDerivAt (fun a => eta (normalJetPath u a) (normalJetPath v a)) (flatJetPair u v).2 0 := by
  have hT := (normalJetPath_time u).mul (normalJetPath_time v)
  have hX := (normalJetPath_axis u).mul (normalJetPath_axis v)
  convert (hT.neg.add hX) using 1
  · funext a
    simp only [eta,Pi.neg_apply,Pi.mul_apply,Pi.add_apply]
    ring
  · simp only [normalJetPath_zero,flatJetPair,eta,Prod.snd]
    ring

/-- For rays with an actual strict sign discriminator at the flat branch,
the signed intrinsic Gram angle along those jets is locally the
difference of measured rapidities, and its derivative is their rate
difference. Zero or null discriminators are not treated as a branch. -/
theorem signed_gram_angle_jet (u v : NJet ℝ) (pos : Bool)
    (hu : 0<eta u.v u.v) (hv : 0<eta v.v v.v)
    (hs : if pos then 0<SignedGramAngle.orientedArea u.v v.v
      else SignedGramAngle.orientedArea u.v v.v<0) :
    HasDerivAt (fun a => SignedGramAngle.signedAngle pos
      (eta (normalJetPath u a) (normalJetPath u a))
      (eta (normalJetPath v a) (normalJetPath v a))
      (eta (normalJetPath u a) (normalJetPath v a))) (rayRate v-rayRate u) 0 := by
  have hc (w : NJet ℝ) : Continuous (fun a => eta (normalJetPath w a) (normalJetPath w a)) := by
    unfold eta normalJetPath addNV mulNV
    fun_prop
  have hcs : Continuous (fun a => SignedGramAngle.orientedArea (normalJetPath u a) (normalJetPath v a)) := by
    unfold SignedGramAngle.orientedArea normalJetPath addNV mulNV
    fun_prop
  have H1 : ∀ᶠ a in 𝓝 (0:ℝ), 0<eta (normalJetPath u a) (normalJetPath u a) :=
    (hc u).continuousAt.eventually (Ioi_mem_nhds (by simpa only [normalJetPath_zero] using hu))
  have H2 : ∀ᶠ a in 𝓝 (0:ℝ), 0<eta (normalJetPath v a) (normalJetPath v a) :=
    (hc v).continuousAt.eventually (Ioi_mem_nhds (by simpa only [normalJetPath_zero] using hv))
  have H3 : ∀ᶠ a in 𝓝 (0:ℝ), if pos then
      0≤SignedGramAngle.orientedArea (normalJetPath u a) (normalJetPath v a)
      else SignedGramAngle.orientedArea (normalJetPath u a) (normalJetPath v a)≤0 := by
    cases pos
    · have h0 : SignedGramAngle.orientedArea (normalJetPath u 0) (normalJetPath v 0)<0 := by
        simpa only [normalJetPath_zero,Bool.false_eq_true,if_false] using hs
      have H := hcs.continuousAt.eventually (Iio_mem_nhds h0)
      filter_upwards [H] with a ha
      simpa using ha.le
    · have h0 : 0<SignedGramAngle.orientedArea (normalJetPath u 0) (normalJetPath v 0) := by
        simpa only [normalJetPath_zero,if_true] using hs
      have H := hcs.continuousAt.eventually (Ioi_mem_nhds h0)
      filter_upwards [H] with a ha
      simpa using ha.le
  apply ((rayRapidity_jet v hv).sub (rayRapidity_jet u hu)).congr_of_eventuallyEq
  filter_upwards [H1,H2,H3] with a h1 h2 h3
  exact SignedGramAngle.signed_angle_difference _ _ pos h1 h2 h3

abbrev GramPacket := ℝ×ℝ×ℝ

def signedAngleMap (pos : Bool) (z : GramPacket) : ℝ :=
  SignedGramAngle.signedAngle pos z.1 z.2.1 z.2.2

theorem signedAngleMap_differentiable (pos : Bool) (z : GramPacket)
    (hd : 0<SignedGramAngle.gramDiscriminant z.1 z.2.1 z.2.2)
    (h₁ : 0<z.1) (h₂ : 0<z.2.1) :
    DifferentiableAt ℝ (signedAngleMap pos) z := by
  let V : GramPacket→ℝ := fun x => SignedGramAngle.signedArea pos x.1 x.2.1 x.2.2
  have hD : ContDiffAt ℝ 1
      (fun x : GramPacket => SignedGramAngle.gramDiscriminant x.1 x.2.1 x.2.2) z := by
    unfold SignedGramAngle.gramDiscriminant
    fun_prop
  have hV : ContDiffAt ℝ 1 V z := by
    cases pos
    · exact (hD.sqrt hd.ne').neg
    · exact hD.sqrt hd.ne'
  have hs : (V z)^2=SignedGramAngle.gramDiscriminant z.1 z.2.1 z.2.2 := by
    cases pos <;> simp [V,SignedGramAngle.signedArea,Real.sq_sqrt hd.le]
  have hprod : (z.2.2+V z)*(z.2.2-V z)=z.1*z.2.1 := by
    unfold SignedGramAngle.gramDiscriminant at hs
    nlinarith only [hs]
  have hn : (z.2.2+V z)*(z.2.2-V z)≠0 := by
    rw [hprod]
    exact mul_ne_zero h₁.ne' h₂.ne'
  have hnn := mul_ne_zero_iff.mp hn
  have hq : ContDiffAt ℝ 1 (fun z : GramPacket => z.2.2) z := by fun_prop
  have hnum : ContDiffAt ℝ 1 (fun w : GramPacket => w.2.2+V w) z := hq.add hV
  have hden : ContDiffAt ℝ 1 (fun w : GramPacket => w.2.2-V w) z := hq.sub hV
  have hden0 : (fun w : GramPacket => w.2.2-V w) z≠0 := hnn.2
  have hfrac : ContDiffAt ℝ 1 (fun w : GramPacket => (w.2.2+V w)/(w.2.2-V w)) z :=
    hnum.div hden hden0
  have hlog := hfrac.log (div_ne_zero hnn.1 hnn.2)
  have hfull : ContDiffAt ℝ 1 (signedAngleMap pos) z := contDiffAt_const.mul hlog
  exact hfull.differentiableAt (by norm_num)

/-- The actual intrinsic Gram data need only agree to first order with
the symmetric tetrad model, not agree for nonzero perturbation. The
strict logarithmic branch is differentiated as a function of the same
three squared products. -/
theorem signed_gram_angle_of_matching_jet (u v : NJet ℝ) (pos : Bool)
    (hu : 0<eta u.v u.v) (hv : 0<eta v.v v.v)
    (hs : if pos then 0<SignedGramAngle.orientedArea u.v v.v
      else SignedGramAngle.orientedArea u.v v.v<0)
    (r s q : ℝ→ℝ)
    (r0 : r 0=eta u.v u.v) (s0 : s 0=eta v.v v.v) (q0 : q 0=eta u.v v.v)
    (hr : HasDerivAt r (flatJetPair u u).2 0)
    (hsd : HasDerivAt s (flatJetPair v v).2 0)
    (hq : HasDerivAt q (flatJetPair u v).2 0) :
    HasDerivAt (fun a => SignedGramAngle.signedAngle pos (r a) (s a) (q a))
      (rayRate v-rayRate u) 0 := by
  let Z : GramPacket := ⟨eta u.v u.v,eta v.v v.v,eta u.v v.v⟩
  have hs' : SignedGramAngle.orientedArea u.v v.v≠0 := by
    cases pos
    · exact (show SignedGramAngle.orientedArea u.v v.v<0 from hs).ne
    · exact (show 0<SignedGramAngle.orientedArea u.v v.v from hs).ne'
  have hd : 0<SignedGramAngle.gramDiscriminant Z.1 Z.2.1 Z.2.2 := by
    change 0<SignedGramAngle.gramDiscriminant (eta u.v u.v) (eta v.v v.v) (eta u.v v.v)
    rw [←SignedGramAngle.area_discriminant]
    exact sq_pos_of_ne_zero hs'
  have ha := (signedAngleMap_differentiable pos Z hd hu hv).hasFDerivAt
  have hM := (gram_of_normalJetPath_derivative u u).prodMk
    ((gram_of_normalJetPath_derivative v v).prodMk (gram_of_normalJetPath_derivative u v))
  have hM₁ := ha.comp_hasDerivAt_of_eq (0:ℝ) hM (by simp only [Z,normalJetPath_zero])
  have hA := ha.comp_hasDerivAt_of_eq (0:ℝ) (hr.prodMk (hsd.prodMk hq)) (by simp only [Z,r0,s0,q0])
  have hR := signed_gram_angle_jet u v pos hu hv hs
  have hEq := hM₁.unique hR
  simpa only [Function.comp_def,signedAngleMap,hEq] using hA

def cellPlanePencil (S : AffineCell) (p : Coord→EdgeMetric Coord) (a : ℝ) (u v : Coord) : ℝ :=
  flatPair u v+a*interpBilinear S p u v

theorem cellPlanePencil_derivative (S : AffineCell) (p : Coord→EdgeMetric Coord) (u v : Coord) :
    HasDerivAt (fun a => cellPlanePencil S p a u v) (interpBilinear S p u v) 0 := by
  convert ((hasDerivAt_id (0:ℝ)).mul_const (interpBilinear S p u v)).const_add (flatPair u v) using 1
  · funext a; rfl
  · simp

def PhysicalNormalPlane.actualSchurPencil (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord→EdgeMetric Coord) (a : ℝ) (u v : NVec ℝ) : ℝ :=
  let H₀ := P.triangle.tangent (refAxis 0)
  let H₁ := P.triangle.tangent (refAxis 1)
  let x := P.physical u
  let y := P.physical v
  let g := cellPlanePencil S p a
  scalarSchur (g H₀ H₀) (g H₀ H₁) (g H₁ H₁) (g H₀ x) (g H₁ x)
    (g H₀ y) (g H₁ y) (g x y)

theorem PhysicalNormalPlane.pair_triangle_zero (P : PhysicalNormalPlane) (u : NVec ℝ) (x : Ref 2) :
    flatPair (P.triangle.tangent x) (P.physical u)=0 := by
  rw [flatPair_comm]
  simp [PhysicalNormalPlane.physical,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,P.ntri,P.mtri,-flatPair_apply]

theorem PhysicalNormalPlane.schurPencil_zero (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord→EdgeMetric Coord) (u v : NVec ℝ) : P.actualSchurPencil S p 0 u v=eta u v := by
  unfold PhysicalNormalPlane.actualSchurPencil
  dsimp only
  simp only [cellPlanePencil,zero_mul,add_zero,P.pair_triangle_zero,P.physical_pair,
    scalarSchur,mul_zero,zero_mul,sub_zero,add_zero,zero_div]

theorem PhysicalNormalPlane.schurPencil_jet (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord→EdgeMetric Coord) (u v : NVec ℝ)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a => P.actualSchurPencil S p a u v) (perturb (P.metric S p) u v) 0 := by
  rw [P.metric_pair]
  unfold PhysicalNormalPlane.actualSchurPencil
  dsimp only
  apply scalarSchur_first_deriv
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · exact cellPlanePencil_derivative _ _ _ _
  · simp only [cellPlanePencil,zero_mul,add_zero,P.pair_triangle_zero]
  · simp only [cellPlanePencil,zero_mul,add_zero,P.pair_triangle_zero]
  · simp only [cellPlanePencil,zero_mul,add_zero,P.pair_triangle_zero]
  · simp only [cellPlanePencil,zero_mul,add_zero,P.pair_triangle_zero]
  · simpa only [cellPlanePencil,zero_mul,add_zero] using hn

def PhysicalNormalPlane.wedgePencil (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord→EdgeMetric Coord) (pos : Bool) (u v : NVec ℝ) (a : ℝ) : ℝ :=
  SignedGramAngle.signedAngle pos (P.actualSchurPencil S p a u u)
    (P.actualSchurPencil S p a v v) (P.actualSchurPencil S p a u v)

theorem PhysicalNormalPlane.wedgePencil_jet (P : PhysicalNormalPlane) (S : AffineCell)
    (p : Coord→EdgeMetric Coord) (pos : Bool) (u v : NVec ℝ)
    (hu : 0<eta u u) (hv : 0<eta v v)
    (hs : if pos then 0<SignedGramAngle.orientedArea u v else SignedGramAngle.orientedArea u v<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (P.wedgePencil S p pos u v)
      (rayRate (metricFrame (1/2) (P.metric S p) v)-
        rayRate (metricFrame (1/2) (P.metric S p) u)) 0 := by
  let frame := metricFrame (1/2) (P.metric S p)
  have hj (x y : NVec ℝ) :
      (flatJetPair (frame x) (frame y)).2=perturb (P.metric S p) x y :=
    congrArg Prod.snd (frame_realizes_metric (1/2) (by norm_num) (P.metric S p) x y)
  apply signed_gram_angle_of_matching_jet (frame u) (frame v) pos hu hv hs
    (fun a => P.actualSchurPencil S p a u u) (fun a => P.actualSchurPencil S p a v v)
    (fun a => P.actualSchurPencil S p a u v)
    (P.schurPencil_zero S p u u) (P.schurPencil_zero S p v v) (P.schurPencil_zero S p u v)
  · rw [hj]
    exact P.schurPencil_jet S p u u hn
  · rw [hj]
    exact P.schurPencil_jet S p v v hn
  · rw [hj]
    exact P.schurPencil_jet S p u v hn

theorem indexed_wedge_rate_sum {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (p : Coord→EdgeMetric Coord)
    (sameCell : ∀ i,(X i).after=(X (next i)).before) :
    (∑ i : I,
      (rayRate (metricFrame (1/2) (P.metric (X i).after p) (X (next i)).ray)-
        rayRate (metricFrame (1/2) (P.metric (X i).after p) (X i).ray)))=
      -(∑ i : I,(X i).transition p) := by
  let R := fun (S : AffineCell) (i : I) => rayRate (metricFrame (1/2) (P.metric S p) (X i).ray)
  have h : (∑ i : I,R (X i).after (next i))=∑ i : I,R (X i).before i := by
    calc
      _=∑ i : I,R (X (next i)).before (next i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sameCell i]
      _=_ := Equiv.sum_comp next (fun i => R (X i).before i)
  have hx (i : I) : (X i).transition p=R (X i).after i-R (X i).before i :=
    ((X i).rayRate_jump p).symm
  change (∑ i : I,(R (X i).after (next i)-R (X i).after i))=_
  simp only [hx,Finset.sum_sub_distrib,h]
  ring

theorem indexed_actual_wedge_pencil_total_jet {I : Type} [Fintype I] {P : PhysicalNormalPlane}
    (X : I→PlaneIncidence P) (next : Equiv.Perm I) (p : Coord→EdgeMetric Coord)
    (sameCell : ∀ i,(X i).after=(X (next i)).before) (pos : I→Bool)
    (strict : ∀ i, if pos i then 0<SignedGramAngle.orientedArea (X i).ray (X (next i)).ray
      else SignedGramAngle.orientedArea (X i).ray (X (next i)).ray<0)
    (hn : let x := P.triangle.tangent (refAxis 0); let y := P.triangle.tangent (refAxis 1);
      flatPair x x*flatPair y y-(flatPair x y)^2≠0) :
    HasDerivAt (fun a => ∑ i : I,P.wedgePencil (X i).after p (pos i) (X i).ray (X (next i)).ray a)
      (-(∑ i : I,(X i).transition p)) 0 := by
  rw [←indexed_wedge_rate_sum X next p sameCell]
  have hEach (i : I) := P.wedgePencil_jet (X i).after p (pos i) (X i).ray (X (next i)).ray
    (by rw [(X i).ray_unit]; norm_num)
    (by rw [(X (next i)).ray_unit]; norm_num) (strict i) hn
  convert HasDerivAt.sum (u:=Finset.univ) (fun i _ => hEach i) using 1
  funext a
  simp [_root_.sum_apply]

end
end SAQG.Sections.Gravity.ReggeInterpolation
