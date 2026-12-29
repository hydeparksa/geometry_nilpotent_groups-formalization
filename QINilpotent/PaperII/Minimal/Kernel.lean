module

public import QINilpotent.PaperII.Minimal.Rank

/-! The triple tensor tests precisely commutation with the second stratum. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module Set
open scoped ContDiff

universe u v w
variable {G : Type u} {L : Type v} {V : Type w} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)


omit [IsIsometricSMul G G] [FiniteDimensional ℝ V] [FiniteDimensional ℝ L] in
theorem first_kernel_iff (x : V) :
    x ∈ H.tensor.first ↔ ∀ z ∈ stratum e i 1, e.ad (i x) z = 0 := by
  rw [Triple.mem_first]
  constructor
  · intro h z hz
    rw [stratum] at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,u,k,rfl⟩ := hy
      obtain ⟨w,rfl⟩ : u ∈ i.range := k
      exact h v w
    | zero => exact map_zero _
    | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
    | smul _ _ _ a => rw [map_smul,a,smul_zero]
  exact fun h v w => h _ (mem_next_stratum v (mem_first_stratum e i w))

end QINilpotent.PaperII.Stratified
