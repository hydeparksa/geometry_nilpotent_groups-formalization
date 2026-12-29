module

public import QINilpotent.PaperI.LoopLength.Little
public import QINilpotent.PaperI.LoopLength.Transfer

/-! Passing a subquadratic intrinsic estimate to a derived flow. -/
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

include C m in
theorem little_derived {w : G → ℝ≥0∞ → ℝ} {Y : L} (hY : Y ∈ derived e N)
    (h : Subquadratic (fun g : J => w g.val)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, w (e.exp (t • Y)) 2 ≤ ε * t := by
  let A := Geometry.Free.model N (Nat.succ_pos n)
  obtain ⟨Z,hz,rfl⟩ := lift_derived C A (Nat.le_succ n) hY
  let π := into C m A (Nat.le_succ n)
  have hc : Continuous π := cont_into C m A _
  have hh : Subquadratic (fun g => w (π g).val) := by
    intro B hB ε hε
    filter_upwards [h _ (hB.image hc) ε hε] with k hk g hg
    apply hk (π g)
    rw [← Set.image_pow]
    exact mem_image_of_mem _ hg
  intro ε hε
  filter_upwards [second_little A hz hh ε hε] with t ht
  rw [← map_smul,A.exp_linear]
  exact ht

end QINilpotent.PaperI.Loops
