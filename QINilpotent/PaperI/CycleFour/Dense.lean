module

public import QINilpotent.PaperI.CycleFour.Product

/-! Fourth moments form a dense subspace and multiplication gives a symmetric trilinear integral. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem embed_injective : Function.Injective (embed (μ := μ)) := by
  intro u v he
  apply Lp.ext
  exact (embed_ae u).symm.trans (he.symm ▸ embed_ae v)

theorem embed_dense : DenseRange (embed (μ := μ)) := by
  intro u
  let R : Submodule ℝ (Hilbert μ) := (LinearMap.range (embed (μ := μ)).toLinearMap)
  change u ∈ R.topologicalClosure
  apply Lp.induction (by norm_num) (fun u => u ∈ R.topologicalClosure)
  · intro c s hs hμ
    apply R.le_topologicalClosure
    refine ⟨indicatorConstLp 4 hs hμ.ne c,?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    exact (embed_ae _).trans (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)
  · exact fun _ _ _ _ _ hx hy => R.topologicalClosure.add_mem hx hy
  · exact R.isClosed_topologicalClosure

theorem times_swap (u v w : Fourth μ) :
    ⟪times u v,embed w⟫ = ⟪embed u,times v w⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [times_ae u v,embed_ae w,embed_ae u,times_ae v w] with x a b c d
  rw [a,b,c,d]
  change w x * (u x * v x) = v x * w x * u x
  ring

end QINilpotent.PaperI.Mark
