module

public import QINilpotent.PaperI.LoopDisplacement.Box

/-! An intrinsic power on the inner subgroup controls any bounded family of stretched conjugates. -/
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

variable {X Y : L} {a b d : ℝ} {w : G → ℝ≥0∞ → ℝ}
include C m in
theorem conjugate_power (hX : X ∈ N) (hY : Y ∈ derived e N)
    (rel : Relative e X Y b d) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (h : PowerOn J w a) (K : ℝ) :
    ∃ B : ℝ≥0∞ → ℝ, Allowance B ∧ ∀ R s t : ℝ, 1 ≤ R → |s| ≤ K*R → |t| ≤ R^b →
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (e.exp (s • X) * e.exp (t • Y) * (e.exp (s • X))⁻¹) p ≤ B p * R^(d*a) := by
  let A := Geometry.Free.model N (Nat.succ_pos n)
  obtain ⟨Z,hz,hy⟩ := lift_derived C A (Nat.le_succ n) hY
  obtain ⟨B,hB,hb⟩ := conjugate_box C A (Nat.le_succ n) hz hy ⟨X,hX⟩ rel K
  obtain ⟨J₀,hJ,hh⟩ := power_scale A ha (word_power C m A (Nat.le_succ n) h) hB
  refine ⟨J₀,hJ,fun R s t hr hs ht p hp he => ?_⟩
  obtain ⟨g,hg,h₀⟩ := hb R s t hr hs ht
  change _ = e.exp (s • X) * e.exp (t • Y) * (e.exp (s • X))⁻¹ at h₀
  rw [← h₀,Real.rpow_mul (by linarith : 0 ≤ R)]
  exact hh _ (Real.one_le_rpow hr hd) g hg p hp he

end QINilpotent.PaperI.Loops
