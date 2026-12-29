module

public import QINilpotent.PaperI.CostQuotient.Action

/-! Every class with vanishing second difference is fixed by the translation. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {h a : ℝ} {x y : ℝ → Hilbert μ} {g : ℝ → G}

theorem atPower_add {b : x ∈ budget μ h} {c : y ∈ budget μ h} :
    atPower h x b + atPower h y c = atPower h (x+y) ((budget μ h).add_mem b c) := rfl

theorem atPower_sub {b : x ∈ budget μ h} {c : y ∈ budget μ h} :
    atPower h x b - atPower h y c = atPower h (x-y) ((budget μ h).sub_mem b c) := rfl

theorem atPower_smul (t : ℝ) {b : x ∈ budget μ h} :
    t • atPower h x b = atPower h (t • x) ((budget μ h).smul_mem _ b) := rfl

namespace Spatial

theorem onPower_apply (b : x ∈ budget μ h) :
    T.onPower h g (atPower h x b) = atPower h (translate S g x) (T.translate_budget g x b) :=
  Submodule.mapQ_apply _ _ _ (h := T.shift_negligible h g) _

theorem onPower_fixed (g : ℝ → G) (v : AtPower μ h)
    (hv : T.onPower h g (T.onPower h g v - v) = T.onPower h g v - v) :
    T.onPower h g v = v := by
  induction v using Submodule.Quotient.induction_on with
  | H x =>
    change T.onPower h g (T.onPower h g (atPower h x.val x.property) - atPower h x.val x.property) =
      T.onPower h g (atPower h x.val x.property) - atPower h x.val x.property at hv
    rw [T.onPower_apply,atPower_sub,T.onPower_apply,atPower_eq] at hv
    change T.onPower h g (atPower h x.val x.property) = atPower h x.val x.property
    rw [T.onPower_apply,atPower_eq]
    exact smaller_difference T x.property.1 x.property.2 _ rfl hv

end Spatial

end QINilpotent.PaperI.Scaling
