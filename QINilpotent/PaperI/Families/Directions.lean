module

public import QINilpotent.PaperI.Families.Transfer

/-! Families of lines in an arbitrary subgroup form a Lie subalgebra. -/
@[expose] public section
namespace QINilpotent.PaperI.Families
open Module Set
open Filter Topology
open scoped ContDiff Pointwise

variable {I J G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    (C : CentralFiltration e c)
variable {U V : Submodule ℝ (I → L)}
variable [FiniteDimensional ℝ L]
variable {S : Subgroup (I → G)} {x y : I → L}

namespace Lines

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem one (h : Lines e S x) : (fun i => e.exp (x i)) ∈ S := by simpa using h 1

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem smul (h : Lines e S x) (t : ℝ) : Lines e S (t • x) := by
  intro a
  simpa only [Pi.smul_apply,smul_smul] using h (a*t)

include C

theorem add (h : Lines e S x) (k : Lines e S y) : Lines e S (x+y) := by
  intro a
  refine transfer C (s := {x,y}) (by simp) (by simp [h,k]) ?_
  intro t T ht
  exact (filtration t C).exp_direction
    (Submodule.smul_mem _ a (Submodule.add_mem _ (ht x (by simp)) (ht y (by simp))))

theorem ad (h : Lines e S x) (k : Lines e S y) : Lines e S (bracket e x y) := by
  intro a
  refine transfer C (s := {x,y}) (by simp) (by simp [h,k]) ?_
  intro t T ht
  have hh := ExpChart.ad_directions (filtration t C).smooth (ht x (by simp)) (ht y (by simp))
  rw [chart_ad] at hh
  exact (filtration t C).exp_direction (Submodule.smul_mem _ a hh)

theorem sum {s : Finset J} {z : J → I → L} (hz : ∀ j ∈ s, Lines e S (z j)) :
    Lines e S (∑ j ∈ s, z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a; simp [e.zero,← Pi.one_def]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hz j (by simp)).add C (ih (fun k hk => hz k (Finset.mem_insert_of_mem hk)))

end Lines

end QINilpotent.PaperI.Families
