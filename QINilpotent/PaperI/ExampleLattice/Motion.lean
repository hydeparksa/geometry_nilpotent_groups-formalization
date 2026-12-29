module

public import QINilpotent.PaperI.ExampleLattice.Space
public import QINilpotent.PaperI.HullAction.Koopman
public import QINilpotent.PaperI.HullMeasure.Ergodic
public import QINilpotent.PaperI.CutFlow.Nilpotent

/-! An ergodic joining of countably many compact Heisenberg quotients. The action in each coordinate may be twisted independently. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Lattice
open Module Set Filter Topology
open Heis Paths MeasureTheory Cuts Mark Real
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable def shift (s : Space) (g : H) := g⁻¹ • s

theorem shift_proj (h g : H) : shift (proj h) g = proj (h*g) := by
  rw [proj,proj,mul_inv_rev]
  rfl

theorem shift_rep (s : Space) (g : H) : shift s g = proj (rep s * g) := by
  rw [← shift_proj,proj_rep]

@[simp] theorem shift_one (s : Space) : shift s 1 = s := by simp [shift]

@[simp] theorem shift_mul (s : Space) (g h : H) :
    shift s (g*h) = shift (shift s g) h := by simp [shift,mul_smul]

@[fun_prop] theorem continuous_shift {A : Type*} [TopologicalSpace A] {f : A → Space} {g : A → H}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => shift (f x) (g x)) := hg.inv.smul hf

abbrev Ω := ℕ → Space

noncomputable instance measured : MeasurableSpace Space := borel Space
instance borel_space : BorelSpace Space := ⟨rfl⟩

structure Twist where
  atScale : ℕ → H →* H
  cont : ∀ i, Continuous (atScale i)

namespace Twist
variable (A : Twist)

noncomputable def motion : Hull.Motion H Ω where
  act g s i := shift (s i) (A.atScale i g)
  one s := by ext; simp
  mul g h s := by ext; simp
  cont := by
    refine continuous_pi fun i => ?_
    exact continuous_shift ((continuous_apply i).comp continuous_snd) ((A.cont i).comp continuous_fst)

theorem exists_system : ∃ (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (T : System μ), T.shift = A.motion.act := by
  have : Group.IsNilpotent H := Cuts.nilpotent C
  obtain ⟨μ,hμ,h,e⟩ := A.motion.ergodic_probability
  exact ⟨μ,hμ,⟨h.koopman,_,h,A.motion.one,A.motion.mul,h.apply,h.strong,h.stationary e⟩,rfl⟩

end Twist

end QINilpotent.PaperI.Examples.Lattice
