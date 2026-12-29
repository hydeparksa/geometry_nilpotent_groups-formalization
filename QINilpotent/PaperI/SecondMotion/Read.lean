module

public import QINilpotent.PaperI.SecondMotion.Critical

/-! Reading a scalar first-layer row from the mixed term cancels the entire deterministic bracket. -/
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

noncomputable def row (l : Dual ℝ U) (g : G) : Hilbert μ := fieldVector (m.first_all g l)

omit [IsProbabilityMeasure μ] in
theorem row_ae (l : Dual ℝ U) (g : G) :
    ⇑(m.row l g) =ᵐ[μ] fun ω => l (m.f g ω) := fieldVector_ae _

omit [IsProbabilityMeasure μ] in
theorem row_all (l : Dual ℝ U) (g : G) : All (m.row l g) := fieldVector_all _

include hg in
theorem read (r t : ℝ) (v : U) (ha : m.a (j r) = t • v) :
    (m.mixed (g*g) j - (2 : ℝ) • m.mixed g j) r =
      t • (m.row (B.flip v) (g r * g r) - (2 : ℝ) • m.row (B.flip v) (g r)) := by
  let f := B.flip v
  let y := m.row f (g r * g r)
  let x := m.row f (g r)
  let z := m.mixed (g*g) j r
  let u := m.mixed g j r
  change z - (2 : ℝ) • u = t • (y - (2 : ℝ) • x)
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub z ((2 : ℝ) • u),Lp.coeFn_smul (2 : ℝ) u,
    Lp.coeFn_smul t (y - (2 : ℝ) • x),Lp.coeFn_sub y ((2 : ℝ) • x),Lp.coeFn_smul (2 : ℝ) x,
    m.row_ae f (g r),m.row_ae f (g r * g r),m.mixed_ae (g*g) j r,m.mixed_ae g j r]
    with ω a b c e q h₁ h₂ h₃ h₄
  rw [a,Pi.sub_apply,b,c,Pi.smul_apply,Pi.smul_apply,e,Pi.sub_apply,q,Pi.smul_apply]
  unfold z u y x
  rw [h₁,h₂,h₃,h₄]
  simp only [f,cross,Pi.mul_apply,m.mark (hg r) (hg r),ha,LinearMap.flip_apply,
    map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

end Motion

end QINilpotent.PaperI.Scaling
