module

public import QINilpotent.PaperI.ScaleLayers.Series

/-! Compatible projections along the lower central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)

structure Split where
  back : ∀ i, L →ₗ[ℝ] series C i
  onSeries : ∀ i (x : series C i), back i x = x

theorem split_exists : Nonempty (Split C) := by
  choose p hp using fun i => (series C i).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact ⟨p,fun i x => LinearMap.congr_fun (hp i) x⟩

namespace Split

variable {C} (P : Split C)

noncomputable def tail : ℕ → L →ₗ[ℝ] L
  | 0 => LinearMap.id
  | i+1 => (series C (i+1)).subtype.comp ((P.back (i+1)).comp (tail i))

@[simp] theorem tail_zero (x : L) : P.tail 0 x = x := rfl

theorem mem (i : ℕ) (x : L) : P.tail i x ∈ series C i := by
  cases i with
  | zero => exact Submodule.mem_top
  | succ i => exact (P.back _ _).property

theorem fix {i : ℕ} {x : L} (h : x ∈ series C i) : P.tail i x = x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (P.back _ (P.tail i x)).val = x
    rw [ih ((intrinsic C).nested (Nat.le_succ i) h)]
    exact congrArg Subtype.val (P.onSeries _ ⟨x,h⟩)

theorem tail_early {i j : ℕ} (h : i ≤ j) (x : L) :
    P.tail i (P.tail j x) = P.tail j x := P.fix ((intrinsic C).nested h (P.mem _ _))

theorem tail_late {i j : ℕ} (h : i ≤ j) (x : L) :
    P.tail j (P.tail i x) = P.tail j x := by
  induction j, h using Nat.le_induction with
  | base => exact P.fix (P.mem _ _)
  | succ j _ ih =>
    change (P.back _ (P.tail j (P.tail i x))).val = _
    rw [ih]
    rfl

theorem stopped {i : ℕ} (hi : c ≤ i) (x : L) : P.tail i x = 0 := by
  have hh := (intrinsic C).nested hi (P.mem i x)
  rwa [(intrinsic C).stop,Submodule.mem_bot] at hh

end Split

end QINilpotent.PaperI.Scaling
