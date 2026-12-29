module

public import QINilpotent.PaperI.InnerAction.Actual

/-! The product rule for moving rows, without choosing a norm on the row space. -/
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

omit [InnerProductSpace ℝ E] in
theorem expand [NormedSpace ℝ E] (T : V →ₗ[ℝ] E) (v : V) :
    T v = ∑ i, (Module.finBasis ℝ V).coord i v • T (Module.finBasis ℝ V i) := by
  let b := Module.finBasis ℝ V
  have hh := congrArg T (b.sum_repr v)
  simp only [map_sum,map_smul] at hh
  exact hh.symm

omit [InnerProductSpace ℝ E] in
theorem differentiate [NormedSpace ℝ E] {T : ℝ → V →ₗ[ℝ] E} {t : ℝ} {d : V →ₗ[ℝ] E}
    (der : ∀ v, HasDerivAt (fun r => T r v) (d v) t)
    {w : ℝ → V} {v : V} (flow : ∀ f : Dual ℝ V, HasDerivAt (fun r => f (w r)) (f v) t) :
    HasDerivAt (fun r => T r (w r)) (d (w t) + T t v) t := by
  rw [expand d,expand (T t),← Finset.sum_add_distrib]
  conv => arg 1; intro r; rw [expand]
  exact HasDerivAt.fun_sum fun i _ =>
    (flow ((Module.finBasis ℝ V).coord i)).smul (der (Module.finBasis ℝ V i))

omit [InnerProductSpace ℝ E] in
theorem continuous_pair [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
    {T : X → V →ₗ[ℝ] E} {w : X → V} (ct : ∀ v, Continuous (fun x => T x v))
    (cw : ∀ f : Dual ℝ V, Continuous (fun x => f (w x))) :
    Continuous (fun x => T x (w x)) := by
  conv => arg 1; intro x; rw [expand]
  exact continuous_finsetSum _ fun i _ => (cw _).smul (ct _)

end Parallel

end QINilpotent.PaperI.Mark
