module

public import QINilpotent.PaperI.FieldCost.Hilbert

/-! The scalar second equation. The deterministic half-bracket is retained in the mixed coefficient. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}

structure Motion (T : Spatial S) (D : Subgroup G) (B : U →ₗ[ℝ] Dual ℝ U) where
  a : G → U
  f : G → Ω → U
  k : G → Ω → ℝ
  skew : ∀ u v, B u v = -B v u
  mark : ∀ ⦃g⦄, g ∈ D → ∀ ⦃j⦄, j ∈ D → a (g*j) = a g + a j
  first : ∀ ⦃g⦄, g ∈ D → ∀ ⦃j⦄, j ∈ D → ∀ᵐ ω ∂μ,
    f (g*j) ω = f g ω + f j (T.shift g ω)
  second : ∀ ⦃g⦄, g ∈ D → ∀ ⦃j⦄, j ∈ D → ∀ᵐ ω ∂μ,
    k (g*j) ω = k g ω + k j (T.shift g ω) +
      B (f g ω + (1/2 : ℝ) • a g) (a j) + (1/2 : ℝ) * B (f g ω) (f j (T.shift g ω))
  first_all : ∀ g (l : Dual ℝ U), HasMoments μ (fun ω => l (f g ω))
  second_all : ∀ g, HasMoments μ (k g)
  first_one : ∀ᵐ ω ∂μ, f 1 ω = 0
  second_one : ∀ᵐ ω ∂μ, k 1 ω = 0

namespace Motion
variable (m : Motion T D B)

noncomputable def cross (g j : G) (ω : Ω) := B (m.f g ω + (1/2 : ℝ) • m.a g) (m.a j)

omit [IsProbabilityMeasure μ] in
theorem mark_one : m.a 1 = 0 := by
  simpa only [one_mul,left_eq_add] using m.mark D.one_mem D.one_mem

theorem cross_all (g j : G) : HasMoments μ (m.cross g j) := by
  have hh := (m.first_all g (B.flip (m.a j))).add (HasMoments.const (B ((1/2 : ℝ) • m.a g) (m.a j)))
  refine hh.congr (Eventually.of_forall fun ω => ?_)
  simp only [cross,map_add,LinearMap.add_apply,LinearMap.flip_apply]

noncomputable def lower (g : ℝ → G) (r : ℝ) := fieldVector (m.second_all (g r))

noncomputable def mixed (g j : ℝ → G) (r : ℝ) := fieldVector (m.cross_all (g r) (j r))

end Motion

end QINilpotent.PaperI.Scaling
