module

public import QINilpotent.PaperI.StationaryVelocity.Metric

/-! The right action on a compact probability space acts on functions on the left. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]

structure Motion (G Ω : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace Ω] where
  act : G → Ω → Ω
  one : ∀ ω, act 1 ω = ω
  mul : ∀ g h ω, act (g*h) ω = act h (act g ω)
  cont : Continuous (Function.uncurry act)

namespace Motion
variable (T : Motion G Ω)

theorem shift (g : G) : Continuous (T.act g) :=
  T.cont.comp (continuous_const.prodMk continuous_id)

theorem orbit (ω : Ω) : Continuous (fun g => T.act g ω) :=
  T.cont.comp (continuous_id.prodMk continuous_const)

noncomputable def translation (g : G) : Ω ≃ₜ Ω where
  toFun := T.act g
  invFun := T.act g⁻¹
  left_inv ω := by rw [← T.mul,mul_inv_cancel,T.one]
  right_inv ω := by rw [← T.mul,inv_mul_cancel,T.one]
  continuous_toFun := T.shift g
  continuous_invFun := T.shift _

variable [MeasurableSpace Ω]

def Invariant (μ : Measure Ω) : Prop :=
  ∀ g, MeasurePreserving (T.act g) μ μ

def Ergodic (μ : Measure Ω) [IsFiniteMeasure μ] : Prop :=
  ∀ u : Hilbert μ, (∀ g, ⇑u =ᵐ[μ] u ∘ T.act g) → ∃ t : ℝ, u = t • ones μ

end Motion

end QINilpotent.PaperI.Hull
