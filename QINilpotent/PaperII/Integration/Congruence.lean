module

public import QINilpotent.Common.InverseDexp

/-! Changing the base point in one term of the central filtration
changes the inverse differential of the exponential in the next term. -/
@[expose] public section
namespace QINilpotent.PaperII.Integration
open Module Filter Topology Set
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    {x y u v : L} {j : ℕ}

theorem power {M : Submodule ℝ L} {A B : L →L[ℝ] L}
    (h : ∀ a b, a - b ∈ M → A a - B b ∈ M)
    (d : u - v ∈ M) (n : ℕ) : (A^n) u - (B^n) v ∈ M := by
  induction n with
  | zero => exact d
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact h _ _ ih

theorem ad (p : x - y ∈ C.stage j) (q : u - v ∈ C.stage (j+1)) :
    e.ad (-x) u - e.ad (-y) v ∈ C.stage (j+1) := by
  have t : e.ad (-x) u - e.ad (-y) v = e.ad u (x-y) + e.ad (-y) (u-v) := by
    rw [ExpChart.ad_skew C.smooth u]
    simp only [map_sub,map_neg,sub_apply,neg_apply]
    abel
  rw [t]
  exact Submodule.add_mem _ (C.lower _ p) (C.nested (Nat.le_succ _) (C.lower _ q))

theorem dexp (p : x - y ∈ C.stage j) (q : u - v ∈ C.stage (j+1)) :
    e.dexp x u - e.dexp y v ∈ C.stage (j+1) := by
  rw [C.dexp_series,C.dexp_series,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro n _
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (power (fun _ _ h => ad C p h) q n)

theorem psi (p : x - y ∈ C.stage j) (w : L) : e.psi x w - e.psi y w ∈ C.stage (j+1) := by
  rw [C.psi_series,C.psi_series,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro n _
  apply power _ (by simp)
  intro a b d
  change (a - e.dexp x a) - (b - e.dexp y b) ∈ _
  rw [sub_sub_sub_comm]
  exact Submodule.sub_mem _ d (dexp C p d)

end QINilpotent.PaperII.Integration
