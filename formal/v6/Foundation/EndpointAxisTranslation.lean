import Foundation.GeneratorDomain
import Foundation.CanonicalContact

/-! The literal rigid translation of the physical center plane.
Both the Gaussian reference and the entire dilation axis move, not just
an abstract Gaussian parameter. §4 lines 775–777. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace SAQG.Foundation.EndpointAxisTranslation
open MeasureTheory Filter Set
open scoped ENNReal Topology
open AreaHilbert LogPolar PlanarFourier PhaseIntertwiner PlanarResolvent
open GeneratorDomain GaussianContact MarginalSpectrum

noncomputable section

def planeSubtract (a p : ℝ×ℝ) : ℝ×ℝ := p-a

theorem planeSubtract_preserving (a : ℝ×ℝ) :
    MeasurePreserving (planeSubtract a) (volume : Measure (ℝ×ℝ)) volume := by
  have h : planeSubtract a=(fun p : ℝ×ℝ=>p + -a) :=
    funext (fun p=>sub_eq_add_neg p a)
  rw [h]
  exact measurePreserving_add_right (volume : Measure (ℝ×ℝ)) (-a)

def planarTranslationMap (a : ℝ×ℝ) : PlanarL2 →ₗᵢ[ℂ] PlanarL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (planeSubtract a) (planeSubtract_preserving a)

theorem planarTranslationMap_rep (a : ℝ×ℝ) (f : PlanarL2) :
    planarTranslationMap a f =ᵐ[volume] fun p=>f (p-a) :=
  Lp.coeFn_compMeasurePreserving f (planeSubtract_preserving a)

theorem planarTranslationMap_add (a b : ℝ×ℝ) (f : PlanarL2) :
    planarTranslationMap a (planarTranslationMap b f)=planarTranslationMap (a+b) f := by
  apply Lp.ext
  have H := (planeSubtract_preserving a).quasiMeasurePreserving.ae_eq_comp
    (planarTranslationMap_rep b f)
  filter_upwards [planarTranslationMap_rep a (planarTranslationMap b f),H,
    planarTranslationMap_rep (a+b) f] with p h₁ h₂ h₃
  change planarTranslationMap b f (p-a)=f ((p-a)-b) at h₂
  rw [h₁,h₂,h₃]
  congr 1
  abel

theorem planarTranslationMap_zero (f : PlanarL2) :
    planarTranslationMap 0 f=f := by
  apply Lp.ext
  filter_upwards [planarTranslationMap_rep 0 f] with p h
  simpa using h

def planarTranslation (a : ℝ×ℝ) : PlanarL2 ≃ₗᵢ[ℂ] PlanarL2 where
  toLinearEquiv :=
    { (planarTranslationMap a).toLinearMap with
      invFun := planarTranslationMap (-a)
      left_inv := by
        intro f
        change planarTranslationMap (-a) (planarTranslationMap a f)=f
        rw [planarTranslationMap_add,neg_add_cancel,planarTranslationMap_zero]
      right_inv := by
        intro f
        change planarTranslationMap a (planarTranslationMap (-a) f)=f
        rw [planarTranslationMap_add,add_neg_cancel,planarTranslationMap_zero] }
  norm_map' := (planarTranslationMap a).norm_map'

theorem planarTranslation_rep (a : ℝ×ℝ) (f : PlanarL2) :
    planarTranslation a f =ᵐ[volume] fun p=>f (p-a) :=
  planarTranslationMap_rep a f

theorem planarTranslation_add (a b : ℝ×ℝ) (f : PlanarL2) :
    planarTranslation a (planarTranslation b f)=planarTranslation (a+b) f :=
  planarTranslationMap_add a b f

theorem planarTranslation_zero (f : PlanarL2) : planarTranslation 0 f=f :=
  planarTranslationMap_zero f

theorem planarTranslation_neg_cancel (a : ℝ×ℝ) (f : PlanarL2) :
    planarTranslation (-a) (planarTranslation a f)=f := by
  rw [planarTranslation_add,neg_add_cancel]
  exact planarTranslationMap_zero f

theorem planarTranslation_gaussian {w : ℝ} (hw : 0<w) (a b : ℝ×ℝ) :
    planarTranslation a (planarPrepared hw b.1 b.2)=planarPrepared hw (a+b).1 (a+b).2 := by
  apply Lp.ext
  have hB := (complexGaussian_memLp hw b.1 b.2).coeFn_toLp
  have hC := (planeSubtract_preserving a).quasiMeasurePreserving.ae_eq_comp hB
  filter_upwards [planarTranslation_rep a (planarPrepared hw b.1 b.2),hC,
    (complexGaussian_memLp hw (a+b).1 (a+b).2).coeFn_toLp] with p h₁ h₂ h₃
  change planarPrepared hw b.1 b.2 (p-a)=(packet b.1 b.2 w (p-a) : ℂ) at h₂
  change planarPrepared hw (a+b).1 (a+b).2 p=(packet (a+b).1 (a+b).2 w p : ℂ) at h₃
  rw [h₁,h₂,h₃]
  apply congrArg Complex.ofReal
  unfold packet
  congr 3
  simp [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  ring

/-- The finite unitary dilation with fixed point a rather than zero. -/
def planarAxisDilation (a : ℝ×ℝ) (t : ℝ) (f : PlanarL2) : PlanarL2 :=
  planarTranslation a (planarShift t (planarTranslation (-a) f))

theorem planarAxisDilation_rep (a : ℝ×ℝ) (t : ℝ) (f : PlanarL2) :
    planarAxisDilation a t f =ᵐ[volume] fun p=>
      (Real.exp t : ℂ)*f (a+Real.exp t • (p-a)) := by
  let b := planarTranslation (-a) f
  have hS := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (ℝ×ℝ)) (Real.exp_ne_zero t)).comp (planeSubtract_preserving a).quasiMeasurePreserving
  have hB := hS.ae_eq_comp (planarTranslation_rep (-a) f)
  have hA := (planeSubtract_preserving a).quasiMeasurePreserving.ae_eq_comp (planarShift_actual t b)
  filter_upwards [planarTranslation_rep a (planarShift t b),hA,hB] with p h₁ h₂ h₃
  change planarShift t b (p-a)=planarDil t b (p-a) at h₂
  change b (Real.exp t • (p-a))=f (Real.exp t • (p-a)-(-a)) at h₃
  change planarTranslation a (planarShift t b) p=_
  rw [h₁,h₂]
  change (Real.exp t : ℂ)*b (Real.exp t • (p-a))=_
  rw [h₃,sub_neg_eq_add,add_comm (Real.exp t • (p-a)) a]

def planarAxisDilationGraph (a : ℝ×ℝ) : Submodule ℂ (PlanarL2×PlanarL2) :=
  planarDilationGraph.comap
    ((planarTranslation (-a)).toLinearEquiv.toLinearMap.prodMap
      (planarTranslation (-a)).toLinearEquiv.toLinearMap)

theorem planarAxisDilation_domain_exact (a : ℝ×ℝ) (f g : PlanarL2) :
    (f,g) ∈ planarAxisDilationGraph a ↔
      HasDerivAt (fun t : ℝ=>planarAxisDilation a (-t) f) (Complex.I • g) 0 := by
  constructor
  · intro h
    have h₀ : (planarTranslation (-a) f,planarTranslation (-a) g)∈planarDilationGraph := h
    have h₁ := (exact_planar_dilation_generator_domain _ _).mp h₀
    let K := (planarTranslation a).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have h₂ := K.hasFDerivAt.comp_hasDerivAt 0 h₁
    change HasDerivAt (fun t : ℝ=>planarAxisDilation a (-t) f)
      (planarTranslation a (Complex.I • planarTranslation (-a) g)) 0 at h₂
    rw [map_smul,planarTranslation_add,add_neg_cancel,planarTranslation_zero] at h₂
    exact h₂
  · intro h
    let K := (planarTranslation (-a)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have h₀ := K.hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t : ℝ=>planarTranslation (-a) (planarAxisDilation a (-t) f))
      (planarTranslation (-a) (Complex.I • g)) 0 at h₀
    simp only [planarAxisDilation,planarTranslation_neg_cancel,map_smul] at h₀
    change (planarTranslation (-a) f,planarTranslation (-a) g)∈planarDilationGraph
    exact (exact_planar_dilation_generator_domain _ _).mpr h₀

#print axioms planarTranslation_rep
#print axioms planarTranslation_gaussian
#print axioms planarAxisDilation_rep
#print axioms planarAxisDilation_domain_exact
end
end SAQG.Foundation.EndpointAxisTranslation
