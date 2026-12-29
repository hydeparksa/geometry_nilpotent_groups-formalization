module

public import QINilpotent.PaperI.InnerIncrement.Limits

/-! The two cocycle equations are strong limits of exact identities on the cuts. -/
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

omit [FiniteDimensional ℝ V] [CompleteSpace E] in
theorem zero (v : V) : R.c α S 1 v = 0 := by
  rw [← e.zero,c,e.exp.symm_apply_apply]
  simp [along]

include hS hc hP hp

theorem reversed (g k : G) (v : V) :
    R.m α S (g*k) v = R.m α S g (R.T k v) + S.T g (R.m α S k v) := by
  have hh := (R.limit_m hS hc hP hp g (R.T k v)).add
    ((S.T g).continuous.continuousAt.tendsto.comp (R.limit_m hS hc hP hp k v))
  apply tendsto_nhds_unique (R.limit_m hS hc hP hp (g*k) v)
  convert hh using 1
  funext j
  simp only [Function.comp_apply,map_mul,mul_apply_eq_comp,map_sub]
  abel

theorem cocycle (g k : G) (v : V) :
    R.c α S (g*k) v = R.c α S g v + S.T g (R.c α S k (R.T g⁻¹ v)) := by
  have hh := (R.limit_c hS hc hP hp g v).add
    ((S.T g).continuous.continuousAt.tendsto.comp (R.limit_c hS hc hP hp k (R.T g⁻¹ v)))
  apply tendsto_nhds_unique (R.limit_c hS hc hP hp (g*k) v)
  convert hh using 1
  funext j
  simp only [Function.comp_apply,mul_inv_rev,map_mul,mul_apply_eq_comp,map_sub]
  abel

end Parallel

end QINilpotent.PaperI.Mark
