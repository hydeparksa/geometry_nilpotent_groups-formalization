module

public import QINilpotent.PaperI.LoopLength.Little
public import QINilpotent.PaperI.WordRates.Linear

/-! Size of a one-step defect on the growing prefix of a word. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {B : Set G} {u v : G → G → Ω → ℝ}

structure StepCost (μ : Measure Ω) (B : Set G) (u : G → G → Ω → ℝ) : Prop where
  all : ∀ g h, HasMoments μ (u g h)
  power : ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ n : ℕ, 1 ≤ n → ∀ g ∈ B ^ n, ∀ h ∈ B, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      lpNorm (u g h) p μ ≤ K p * n
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ g ∈ B ^ n, ∀ h ∈ B,
    lpNorm (u g h) 2 μ ≤ ε * n

namespace StepCost

theorem zero : StepCost μ B (fun _ _ _ => 0) := by
  refine ⟨fun _ _ _ _ => MemLp.zero,⟨_,.const 0 le_rfl,?_⟩,?_⟩
  · intro n hn g hg h hh p hp ht
    simp
  intro ε he
  exact Eventually.of_forall fun _ _ _ _ _ => by simp; positivity

theorem add (h : StepCost μ B u) (k : StepCost μ B v) :
    StepCost μ B (fun g y ω => u g y ω + v g y ω) := by
  obtain ⟨K,hK,hk⟩ := h.power
  obtain ⟨J,hJ,hj⟩ := k.power
  refine ⟨fun g y => (h.all g y).add (k.all g y),⟨_,hK.add hJ,?_⟩,?_⟩
  · intro n hn g hg y hy p hp ht
    rw [add_mul]
    exact (lpNorm_add_le (h.all _ _ _ ht) (le_trans (by norm_num) hp)).trans
      (add_le_add (hk n hn g hg y hy p hp ht) (hj n hn g hg y hy p hp ht))
  intro ε he
  filter_upwards [h.small _ (half_pos he),k.small _ (half_pos he)] with n a b g hg y hy
  rw [← add_halves ε,add_mul]
  exact (lpNorm_add_le (h.all _ _ _ (by norm_num)) (by norm_num)).trans
    (add_le_add (a g hg y hy) (b g hg y hy))

theorem sum {ι : Type*} {x : ι → G → G → Ω → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, StepCost μ B (x i)) :
    StepCost μ B (fun g y ω => ∑ i ∈ s, x i g y ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h j (Finset.mem_insert_self _ _)) (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end StepCost

end QINilpotent.PaperI.Loops
