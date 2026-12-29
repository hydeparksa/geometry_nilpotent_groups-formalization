module

public import QINilpotent.PaperI.ScaleLayers.Split

/-! The horizontal summands and their coordinate cut-offs. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)

noncomputable def pr (i : ℕ) := P.tail i - P.tail (i+1)

theorem pr_apply (i : ℕ) (x : L) : P.pr i x = P.tail i x - P.tail (i+1) x := rfl

theorem pr_mem (i : ℕ) (x : L) : P.pr i x ∈ series C i :=
  Submodule.sub_mem _ (P.mem _ _) ((intrinsic C).nested (Nat.le_succ i) (P.mem _ _))

theorem kill {i j : ℕ} (h : i < j) {x : L} (hx : x ∈ series C j) : P.pr i x = 0 := by
  rw [pr_apply,P.fix ((intrinsic C).nested h.le hx),P.fix ((intrinsic C).nested h hx),sub_self]

theorem pr_stop {i : ℕ} (hi : c ≤ i) (x : L) : P.pr i x = 0 := by
  rw [pr_apply,P.stopped hi,P.stopped (hi.trans (Nat.le_succ i)),sub_zero]

theorem tail_pr {i j : ℕ} (h : i < j) (x : L) : P.tail j (P.pr i x) = 0 := by
  rw [pr_apply,map_sub,P.tail_late h.le,P.tail_late h,sub_self]

@[simp] theorem pr_pr (i : ℕ) (x : L) : P.pr i (P.pr i x) = P.pr i x := by
  rw [pr_apply,P.fix (P.pr_mem _ _),P.tail_pr (Nat.lt_succ_self _),sub_zero]

theorem pr_ne {i j : ℕ} (h : i ≠ j) (x : L) : P.pr i (P.pr j x) = 0 := by
  rcases h.lt_or_gt with hj|hj
  · exact P.kill hj (P.pr_mem _ _)
  rw [pr_apply,P.tail_pr hj,P.tail_pr (hj.trans (Nat.lt_succ_self _)),sub_zero]

noncomputable def head (i : ℕ) := LinearMap.id - P.tail i

theorem above (i : ℕ) (x : L) : x - P.head i x ∈ series C i := by
  change x - (x - P.tail i x) ∈ _
  rw [sub_sub_cancel]
  exact P.mem _ _

theorem sum_lt (i : ℕ) (x : L) : ∑ j ∈ Finset.range i, P.pr j x = P.head i x := by
  change _ = x - P.tail i x
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ,ih,pr_apply]; abel

theorem sum (x : L) : ∑ j ∈ Finset.range c, P.pr j x = x := by
  rw [sum_lt]
  change x - P.tail c x = x
  rw [P.stopped le_rfl,sub_zero]

theorem ext {x y : L} (eq : ∀ i < c, P.pr i x = P.pr i y) : x = y := by
  conv_lhs => rw [← P.sum x]
  conv_rhs => rw [← P.sum y]
  exact Finset.sum_congr rfl fun i hi => eq i (Finset.mem_range.mp hi)

end Split

end QINilpotent.PaperI.Scaling
