module

public import QINilpotent.PaperI.PowerSlow.Restricted

/-! The remaining part of le:twoslow amounts to a strict bound for scalar rows of the mixed Hessian. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {G U Z : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    (T : Triple U Z) {D : Subgroup G} {w : Dual ℝ U → G → ℝ≥0∞ → ℝ} {A : Submodule ℝ U}

structure TwoSlow (T : Triple U Z) (A : Submodule ℝ U) : Prop where
  last : Vanishes T ⊤ A A
  first : Vanishes T A A ⊤

def mixed (y x : U) (l : Dual ℝ Z) : Dual ℝ U := l.comp ((T.T y).flip x)

theorem mixed_apply (y x : U) (l : Dual ℝ Z) (z : U) :
    mixed T y x l z = l (T.T y z x) := rfl

theorem two_slow_of_gain (last : Vanishes T ⊤ (remaining D w) (remaining D w))
    (gain : ∀ y ∈ remaining D w, ∀ x, ∀ l : Dual ℝ Z, GainOn D (w (mixed T y x l))) :
    TwoSlow T (remaining D w) := by
  refine ⟨last,fun y hy z hz x _ => ?_⟩
  apply (forall_dual_apply_eq_zero_iff ℝ _).mp
  exact fun l => mem_remaining.mp hz _ (gain y hy x l)

variable {T} {x y : U}

omit [TopologicalSpace G] in
theorem TwoSlow.ends (h : TwoSlow T A) : Vanishes T A ⊤ A := by
  intro x hx y _ z hz
  rw [T.skew,h.first x hx z hz y Submodule.mem_top,neg_zero]

omit [TopologicalSpace G] in
theorem TwoSlow.off (h : TwoSlow T A) (hx : x ∈ A) (hy : y ∈ A) (z : U) :
    T.T x y z = 0 ∧ T.T x z y = 0 ∧ T.T z x y = 0 :=
  ⟨h.first _ hx _ hy z Submodule.mem_top,h.ends _ hx z Submodule.mem_top _ hy,
    h.last z Submodule.mem_top _ hx _ hy⟩

end QINilpotent.PaperI.Powers
