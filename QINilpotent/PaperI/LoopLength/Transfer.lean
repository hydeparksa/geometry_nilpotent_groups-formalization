module

public import QINilpotent.PaperI.LoopLength.Power

/-! Pulling an intrinsic power through the projection of a free group. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {n : ℕ} (C : CentralFiltration e n)
    {N : Submodule ℝ L} {J : Subgroup G} (m : e.matches J N)
    {c : ℕ} (F : Geometry.Free.Model N c) (le : n ≤ c)

variable {w : G → ℝ≥0∞ → ℝ} {a : ℝ} {Y : L}
include m

theorem word_power (h : PowerOn J w a) :
    WordPower (w ∘ F.hom C le N.subtype) a := by
  intro B hB
  obtain ⟨K,hK,hh⟩ := h _ (hB.image (cont_into C m F le))
  refine ⟨K,hK,fun n hn g hg => hh n hn (into C m F le g) ?_⟩
  rw [← Set.image_pow]
  exact mem_image_of_mem _ hg

include C in
theorem power_derived (hY : Y ∈ derived e N)
    (ha : 0 ≤ a) (h : PowerOn J w a) : RayPower e w Y (a/2) := by
  let A := Geometry.Free.model N (Nat.succ_pos n)
  obtain ⟨Z,hz,rfl⟩ := lift_derived C A (Nat.le_succ n) hY
  obtain ⟨K,hK,hh⟩ := second_power A hz ha (word_power C m A (Nat.le_succ n) h)
  refine ⟨K,hK,fun r hr t ht p hp he => ?_⟩
  rw [← map_smul,A.exp_linear]
  exact hh r hr t ht p hp he

end QINilpotent.PaperI.Loops
