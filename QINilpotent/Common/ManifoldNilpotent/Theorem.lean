module

public import QINilpotent.Common.ManifoldNilpotent.Flag

/-! A connected real Lie group with nilpotent Lie algebra has uniformly unipotent adjoint action. The argument works in any centred local coordinates. -/
@[expose] public section
namespace QINilpotent.SmoothExp.Origin
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    (o : Origin E G)

theorem smooth_three (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] :
    LieGroup 𝓘(ℝ,E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

attribute [local instance] smooth_three

open LieModule

variable [FiniteDimensional ℝ E] [PreconnectedSpace G]

theorem unipotent_at {n : ℕ}
    (nil : lowerCentralSeries ℝ (GroupLieAlgebra 𝓘(ℝ,E) G) (GroupLieAlgebra 𝓘(ℝ,E) G) n = ⊥)
    (g : G) : (o.adj g - 1)^n = 0 := by
  let L := GroupLieAlgebra 𝓘(ℝ,E) G
  let P := lowerCentralSeries ℝ L L
  let W (j : ℕ) := (P j).toSubmodule.comap o.identification.symm.toLinearMap
  have mem (j : ℕ) (u : E) : u ∈ W j ↔ o.identification.symm u ∈ P j := Iff.rfl
  apply o.unipotent_of_flag W
  · apply top_unique
    intro x _
    rw [mem]
    simp [P]
  · intro j k a x b
    exact (mem j x).mpr (antitone_lowerCentralSeries ℝ L L a ((mem k x).mp b))
  · apply bot_unique
    intro x b
    have d := (mem n x).mp b
    rw [show P n = ⊥ from nil,LieSubmodule.mem_bot] at d
    exact o.identification.symm.injective (d.trans (map_zero _).symm)
  intro j x a v
  rw [mem,o.infinitesimal_apply,map_neg,LinearEquiv.symm_apply_apply]
  apply (P (j+1)).toSubmodule.neg_mem
  rw [show P (j+1) = _ from lowerCentralSeries_succ ℝ L L j]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) ((mem j x).mp a)

theorem lie_unipotent (nil : LieRing.IsNilpotent (GroupLieAlgebra 𝓘(ℝ,E) G)) :
    ∃ n : ℕ, ∀ g : G, (o.adj g - 1)^n = 0 := by
  obtain ⟨n,k⟩ := LieModule.IsNilpotent.nilpotent ℝ
    (GroupLieAlgebra 𝓘(ℝ,E) G) (GroupLieAlgebra 𝓘(ℝ,E) G)
  exact ⟨n,o.unipotent_at k⟩

end QINilpotent.SmoothExp.Origin
