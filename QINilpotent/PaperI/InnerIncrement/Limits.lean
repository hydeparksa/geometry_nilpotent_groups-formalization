module

public import QINilpotent.PaperI.InnerIncrement.Primitive

/-! The transported primitive differences converge strongly, even when the primitives diverge. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Action G E}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Rows e V} (R : Parallel e s)

namespace Parallel
variable [CompleteSpace E] {α : L →ₗ[ℝ] V →ₗ[ℝ] E} (hS : S.Strong)
    (hc : ∀ a v, α a v ∈ (Space.fixed S ⊤).Wᗮ)
    {P : ℕ → Space S} (hP : Common e P)
    {p : ℕ → V →ₗ[ℝ] E} (hp : ∀ j v, s.Solves (P j) α (p j) v)

include hS hc

theorem centred (g : G) (v : V) : R.c α S g v ∈ (Space.fixed S ⊤).Wᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  let x := e.exp.symm g
  have eq (t : ℝ) : ⟪y,R.along α S x v t⟫ = 0 := by
    rw [along,S.adj,(Space.mem_fixed _ _).mp hy _ (Subgroup.mem_top _)]
    exact (Submodule.mem_orthogonal _ _).mp (hc _ _) _ hy
  change innerSL ℝ y (∫ t : ℝ in 0..1, R.along α S x v t) = 0
  rw [← (innerSL ℝ y).intervalIntegral_comp_comm ((R.cont_along hS α x v).intervalIntegrable _ _)]
  simp [eq]

include hP hp

theorem limit_c (g : G) (v : V) : Tendsto (fun j => S.T g (p j (R.T g⁻¹ v)) - p j v)
    atTop (𝓝 (R.c α S g v)) := by
  simp_rw [← fun j => R.primitive hS (hp j) g v]
  exact hP.centred (R.centred hS hc g v)

theorem limit_m (g : G) (v : V) : Tendsto (fun j => S.T g (p j v) - p j (R.T g v))
    atTop (𝓝 (R.m α S g v)) := by
  simp_rw [← fun j => R.reverse_primitive hS (hp j) g v]
  exact hP.centred (R.centred hS hc _ _)

end Parallel

end QINilpotent.PaperI.Mark
