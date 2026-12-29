module

public import QINilpotent.PaperI.BallCoordinates.Half

/-! Each word ball of radius a fixed multiple of the scale lies inside a compact coordinate box. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}

theorem head_bound (hb : IsCompact B) (i : ℕ) :
    ∃ R, ∀ n : ℕ, ∀ g ∈ B^(2^n), ‖P.head i (P.normal n g)‖ ≤ R := by
  induction i with
  | zero =>
    refine ⟨0,fun _ _ _ => ?_⟩
    rw [← P.sum_lt,Finset.range_zero,Finset.sum_empty,norm_zero]
  | succ i ih =>
    obtain ⟨R,hr⟩ := ih
    obtain ⟨K,hk⟩ := P.next_bound hb hr
    refine ⟨R+K,fun n g hg => ?_⟩
    rw [← P.sum_lt,Finset.sum_range_succ,P.sum_lt]
    exact (norm_add_le _ _).trans (add_le_add (hr n g hg) (hk n g hg))

theorem ball_bound (hb : IsCompact B) :
    ∃ R, ∀ n : ℕ, ∀ g ∈ B^(2^n), ‖P.normal n g‖ ≤ R := by
  obtain ⟨R,hr⟩ := P.head_bound hb c
  refine ⟨R,fun n g hg => ?_⟩
  have hh := hr n g hg
  rwa [← P.sum_lt,P.sum] at hh

theorem compact_ball (hb : IsCompact B) (d : ℕ) :
    ∃ K : Set L, IsCompact K ∧ ∀ n : ℕ, ∀ g ∈ B^(d*2^n), P.normal n g ∈ K := by
  have hd : IsCompact (B^d) := by
    induction d with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ d ih => rw [pow_succ]; exact ih.mul hb
  obtain ⟨R,hr⟩ := P.ball_bound hd
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,fun n g hg => ?_⟩
  rw [pow_mul] at hg
  simpa only [Metric.mem_closedBall,dist_zero_right] using hr n g hg

end Split

end QINilpotent.PaperI.Scaling
