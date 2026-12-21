import Quantum.Section02CollarMemory
import Mathlib.Analysis.Complex.Norm

/-! A literal resolved two-end/two-flight-mode collar. A change of
the remote reflection phase cannot be observed at the left end
until the physical return path reaches it. -/
noncomputable section
set_option autoImplicit false
namespace SAQG.Quantum.Section02

abbrev CollarPort : Type := Prod ℂ ℂ
abbrev CollarRegister : Type := Prod CollarPort CollarPort

def physicalCollarWeight (p : CollarRegister) : ℝ :=
  ‖p.1.1‖^2+‖p.1.2‖^2+‖p.2.1‖^2+‖p.2.2‖^2

def physicalLeftInput (a : ℂ) : CollarRegister := ((a,0),0)

/-- Ports keep the same left/right labels; the two collar slots are
oppositely directed flight amplitudes. -/
def directedPhysicalCollarStep (r : ℂ) : CollarStep CollarPort CollarPort where
  endStep := 0
  fromCollar := (LinearMap.snd ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ)
  toCollar := (LinearMap.fst ℂ ℂ ℂ).prod (r • LinearMap.snd ℂ ℂ ℂ)
  collarStep := 0

@[simp] theorem directed_physical_collar_advance (r : ℂ) (p : CollarRegister) :
    (directedPhysicalCollarStep r).advance p = ((p.2.2,p.2.1),(p.1.1,r*p.1.2)) := by
  simp [CollarStep.advance,directedPhysicalCollarStep]

theorem original_directed_collar_inverse (r : ℂ) (hr : r≠0) :
    Function.Bijective (directedPhysicalCollarStep r).advance := by
  let unadvance (p : CollarRegister) : CollarRegister := ((p.2.1,r⁻¹*p.2.2),(p.1.2,p.1.1))
  have h₁ : Function.LeftInverse unadvance (directedPhysicalCollarStep r).advance := by
    intro p
    rw [directed_physical_collar_advance]
    simp [unadvance,hr]
  have h₂ : Function.RightInverse unadvance (directedPhysicalCollarStep r).advance := by
    intro p
    rw [directed_physical_collar_advance]
    simp [unadvance,hr]
  exact ⟨h₁.injective,h₂.surjective⟩

theorem original_directed_collar_probability_conserved (r : ℂ) (hr : ‖r‖=1) (p : CollarRegister) :
    physicalCollarWeight ((directedPhysicalCollarStep r).advance p)=physicalCollarWeight p := by
  rw [directed_physical_collar_advance]
  simp only [physicalCollarWeight,norm_mul,hr,one_mul]
  ring

theorem original_distant_termination_returns_only_after_flight (r s a : ℂ) :
    let y r (n : ℕ) := ((directedPhysicalCollarStep r).path (physicalLeftInput a) n).1.1
    (∀ n<4, y r n=y s n) ∧ y r 4-y s 4=(r-s)*a ∧
    ((directedPhysicalCollarStep r).path (physicalLeftInput a) 2).1.2=a := by
  dsimp only
  constructor
  · intro n hn
    interval_cases n <;> simp [CollarStep.path,physicalLeftInput]
  · constructor
    · simp [CollarStep.path,physicalLeftInput,sub_mul]
    · simp [CollarStep.path,physicalLeftInput]

theorem original_directed_collar_rejects_instantaneous_replacement (r : ℂ) :
    ¬∃ f : CollarPort→CollarPort, ∀ (z : CollarPort) (n : ℕ),
      ((directedPhysicalCollarStep r).path (z,0) (n+1)).1=
      f ((directedPhysicalCollarStep r).path (z,0) n).1 := by
  apply original_actual_empty_collar_no_memoryless_step (directedPhysicalCollarStep r) (1,0)
  simp [directedPhysicalCollarStep]

#print axioms original_directed_collar_inverse
#print axioms original_directed_collar_probability_conserved
#print axioms original_distant_termination_returns_only_after_flight
#print axioms original_directed_collar_rejects_instantaneous_replacement
end SAQG.Quantum.Section02
