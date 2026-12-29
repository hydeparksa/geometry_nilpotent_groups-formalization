module

public import QINilpotent.PaperI.SecondMotion.Bounds

/-! Including the bound for the second displacement still gives a subgroup of the product. -/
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
omit [IsProbabilityMeasure μ]

structure Bounded (w : TwoScales B) (g : ℝ → G) : Prop where
  control : m.Controlled w g
  cost : FieldCost μ w.height (fun r => m.k (g r))

variable {m w}

omit [FiniteDimensional ℝ U] in
theorem Bounded.one : m.Bounded w 1 :=
  ⟨.one,FieldCost.zero.congr fun _ => EventuallyEq.symm m.second_one⟩

theorem Bounded.mul (a : m.Bounded w g) (b : m.Bounded w j) : m.Bounded w (g*j) := by
  have hc := a.control.cross b.control
  have he := (a.control.area b.control).raise w.strict.le
  exact ⟨a.control.mul b.control,
    (((a.cost.add (b.cost.shift fun r => T.mp (g r))).add hc).add he).congr
      fun r => EventuallyEq.symm (m.second (a.control.mem r) (b.control.mem r))⟩

theorem Bounded.inv (a : m.Bounded w g) : m.Bounded w g⁻¹ := by
  have u := a.control.inv
  have he := (u.area a.control).raise w.strict.le
  have hc := u.cross a.control
  have hs := a.cost.shift fun r => T.mp ((g⁻¹) r)
  refine ⟨u,((hs.add hc).add he).neg.congr fun r => ?_⟩
  have hh := m.second (u.mem r) (a.control.mem r)
  rw [Pi.inv_apply,inv_mul_cancel] at hh
  filter_upwards [hh,m.second_one] with ω hw hz
  rw [hz] at hw
  simp only [cross,Pi.inv_apply]
  linarith

noncomputable def group (m : Motion T D B) (w : TwoScales B) : Subgroup (ℝ → G) where
  carrier := {g | m.Bounded w g}
  one_mem' := .one
  mul_mem' := Bounded.mul
  inv_mem' := Bounded.inv

end Motion

end QINilpotent.PaperI.Scaling
