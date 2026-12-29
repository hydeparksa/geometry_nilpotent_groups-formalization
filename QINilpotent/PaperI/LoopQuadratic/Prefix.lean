module

public import QINilpotent.PaperI.LoopQuadratic.Pair

/-! Summing controlled increments on a word. We enlarge its alphabet by the identity so that all prefixes lie in the same ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {B : Set G} {u v : G → G → Ω → ℝ}
variable {k : G → Ω → ℝ} (m : ∀ g, HasMoments μ (k g))
    (one : k 1 =ᵐ[μ] 0)
    (step : ∀ g h, k (g*h) =ᵐ[μ] fun ω => k g ω + u g h ω)

include m one step

theorem prefix_bound {n : ℕ} (h1 : 1 ∈ B) {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    {M : ℝ} (h : ∀ g ∈ B^n, ∀ y ∈ B, lpNorm (u g y) p μ ≤ M)
    {i : ℕ} (hi : i ≤ n) {g : G} (hg : g ∈ B^i) : lpNorm (k g) p μ ≤ M * i := by
  induction i generalizing g with
  | zero =>
    rw [pow_zero,Set.mem_one] at hg
    rw [hg,lp_ae _ one]
    simp
  | succ i ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := hg
    have le := i.le_succ.trans hi
    rw [lp_ae _ (step x y),Nat.cast_succ,mul_add,mul_one]
    exact (lpNorm_add_le (m x p ht) hp).trans
      (add_le_add (ih le hx) (h x (Set.pow_subset_pow (Subset.rfl) h1 le hx) y hy))

variable [TopologicalSpace G] (d : ∀ B : Set G, IsCompact B → StepCost μ B u)
include d

theorem quadratic_power : WordPower (fun g p => lpNorm (k g) p μ) 2 := by
  intro B hB
  obtain ⟨K,hK,hh⟩ := (d _ (hB.insert 1)).power
  refine ⟨K,hK,fun n hn g hg p hp ht => ?_⟩
  have he := prefix_bound m one step (mem_insert 1 B) (le_trans (by norm_num) hp) ht
    (hh n hn · · · · p hp ht) le_rfl
    (Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) le_rfl hg)
  rwa [Real.rpow_two,sq,← mul_assoc]

theorem quadratic_little : Subquadratic (fun g p => lpNorm (k g) p μ) := by
  intro B hB ε hε
  filter_upwards [(d _ (hB.insert 1)).small ε hε] with n hn g hg
  rw [sq,← mul_assoc]
  exact prefix_bound m one step (mem_insert 1 B) (by norm_num) (by norm_num) hn le_rfl
    (Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) le_rfl hg)

end QINilpotent.PaperI.Loops
