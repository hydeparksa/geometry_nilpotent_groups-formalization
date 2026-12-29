module

public import QINilpotent.PaperI.SecondMotion.Group

/-! At the critical power the motion satisfies the exact two-letter hypothesis. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable [FiniteDimensional ℝ U]


theorem scale_law : ScaleLaw S w.height (m.group w) m.lower m.mixed where
  bound g hg := (show m.Bounded w g from hg).cost.budget (m.lower_ae _)
  cross g hg j hj := by
    change m.Bounded w g at hg
    change m.Bounded w j at hj
    exact (hg.control.cross hj.control).budget (m.mixed_ae _ _)
  second g hg j hj := by
    change m.Bounded w g at hg
    change m.Bounded w j at hj
    exact (hg.control.area hj.control).below (m.area_ae hg.control.mem hj.control.mem) w.strict
  left g hg j hj k _ :=
    m.mixed_left (show m.Bounded w g from hg).control.mem (show m.Bounded w j from hj).control.mem k
  right g _ j hj k hk :=
    m.mixed_right (show m.Bounded w j from hj).control.mem (show m.Bounded w k from hk).control.mem g

structure Letter (m : Motion T D B) (w : TwoScales B) (g : ℝ → G) : Prop where
  control : m.Controlled w g
  small : Below w.height (moments (m.lower g))
  diagonal : Below w.height (moments (m.mixed g g))

variable {m w}

theorem Letter.mem (u : m.Letter w g) : g ∈ m.group w :=
  show m.Bounded w g from ⟨u.control,FieldCost.of_vector
    (fun r => fieldVector_all (m.second_all (g r))) u.small.cost (m.lower_ae _)⟩

theorem Letter.double [Group.IsNilpotent G] (u : m.Letter w g) (v : m.Letter w j) :
    Below w.height (moments (m.mixed (g*g) j - (2 : ℝ) • m.mixed g j)) :=
  (m.scale_law w).doubling T u.mem v.mem ⟨u.small,u.diagonal⟩ ⟨v.small,v.diagonal⟩

end Motion

end QINilpotent.PaperI.Scaling
