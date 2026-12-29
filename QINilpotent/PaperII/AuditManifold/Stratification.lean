module

public import QINilpotent.Common.ManifoldBracket.Comparison
public import Mathlib.Algebra.Lie.Nilpotent

/-! Paper II, §1. A stratification of the ordinary Lie algebra of a real Lie group. We number the first layer by zero, consistently with the chart formalisation. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Filter Topology VectorField Set Metric
open scoped ContDiff Manifold

variable {E M V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    {I : ModelWithCorners ℝ E M} [Group G] [TopologicalSpace G] [ChartedSpace M G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V →ₗ[ℝ] GroupLieAlgebra I G} {W : ℕ → Submodule ℝ (GroupLieAlgebra I G)} {c : ℕ}

structure Stratification (I : ModelWithCorners ℝ E M) {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace M G] [LieGroup I ∞ G]
    (j : V →ₗ[ℝ] GroupLieAlgebra I G) (W : ℕ → Submodule ℝ (GroupLieAlgebra I G))
    (c : ℕ) : Prop where
  injective : Function.Injective j
  start : W 0 = j.range
  step : ∀ k, W (k+1) = Submodule.span ℝ {z | ∃ v y, y ∈ W k ∧ ⁅j v,y⁆ = z}
  total : ⨆ k, W k = ⊤
  direct : iSupIndep W
  stop : W c = ⊥

theorem lie_three (I : ModelWithCorners ℝ E M) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace M G] [LieGroup I ∞ G] : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

attribute [local instance] lie_three

namespace Stratification
variable [LieGroup I ∞ G] [FiniteDimensional ℝ E] (h : Stratification I j W c)
include h

theorem high {k : ℕ} (a : c ≤ k) : W k = ⊥ := by
  induction a with
  | refl => exact h.stop
  | step _ ih => simp [h.step,ih]

omit [FiniteDimensional ℝ E] in
theorem next_mem {k : ℕ} {y : GroupLieAlgebra I G} (v : V) (b : y ∈ W k) :
    ⁅j v,y⁆ ∈ W (k+1) := by
  rw [h.step]
  exact Submodule.subset_span ⟨v,y,b,rfl⟩

theorem bracket {p q : ℕ} {x y : GroupLieAlgebra I G} (a : x ∈ W p) (b : y ∈ W q) :
    ⁅x,y⁆ ∈ W (p+q+1) := by
  induction p generalizing x y q with
  | zero =>
    rw [h.start] at a
    obtain ⟨v,rfl⟩ := a
    simpa only [zero_add] using h.next_mem v b
  | succ p ih =>
    rw [h.step] at a
    induction a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,z,hz,rfl⟩ := hx
      rw [lie_lie]
      apply Submodule.sub_mem
      · rw [Nat.succ_add]
        exact h.next_mem v (ih hz b)
      · rw [Nat.succ_add,← Nat.add_succ]
        exact ih hz (h.next_mem v b)
    | zero => simp
    | add x z _ _ k g => rw [add_lie]; exact Submodule.add_mem _ k g
    | smul a x _ k => rw [smul_lie]; exact Submodule.smul_mem _ _ k

end Stratification
end QINilpotent.PaperII.Audit
