module

public import QINilpotent.PaperI.CostQuotient.Taylor

/-! Interpolation between the full norm and the second difference at a real scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] {S : Action G (Hilbert μ)}
    (T : Spatial S) (g : G) {x : Hilbert μ} (hx : All x)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
namespace Spatial
include T hx hp ht

theorem difference_scale {R : ℝ} (hR : 1 ≤ R) :
    R * size p (S.T g x - x) ≤ 2 * size p x +
      4 * R^2 * size p (S.T g (S.T g x - x) - (S.T g x - x)) := by
  let n := ⌈R⌉₊
  let v := S.T g x - x
  let w := S.T g v - v
  let y := S.T (g^n) x - x
  have hn : R ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
  have he := size_sub (show All y from (T.all _ hx).sub hx) hp ht (y - (n:ℝ) • v)
  rw [sub_sub_cancel,size_smul,abs_of_nonneg (Nat.cast_nonneg _)] at he
  refine (mul_le_mul_of_nonneg_right hn (positive p v)).trans (he.trans (add_le_add ?_ ?_))
  · have hh := size_sub (T.all (g^n) hx) hp ht x
    rw [T.size_eq,← two_mul] at hh
    exact hh
  · refine (T.difference_bound g hx hp ht n).trans (mul_le_mul_of_nonneg_right ?_ (positive p w))
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Spatial

end QINilpotent.PaperI.Scaling
