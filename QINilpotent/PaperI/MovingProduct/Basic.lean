module

public import QINilpotent.PaperI.MovingSmooth.Gain

/-! The derivative of a product of bounded factors. The estimate is independent of the order used to enumerate the product. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {ι : Type*} {K δ : ℝ}

theorem prod_bound {f : ι → ℝ} (s : Finset ι) (h : ∀ i ∈ s, |f i| ≤ K) :
    |∏ i ∈ s, f i| ≤ K^s.card := by
  rw [Finset.abs_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h

variable {X W : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {a : ExpChart X W}

theorem product_rule {v : W} {f g : ι → X → ℝ} (s : Finset ι)
    (jets : ∀ i ∈ s, Directional a v (f i) (g i))
    (hf : ∀ i ∈ s, ∀ x, |f i x| ≤ K)
    (hg : ∀ i ∈ s, ∀ x, |g i x| ≤ K * δ) :
    ∃ G : X → ℝ, Directional a v (fun x => ∏ i ∈ s, f i x) G ∧
      ∀ x, |G x| ≤ s.card * K ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,by simp only [Finset.prod_empty]; exact Directional.const a v 1,
      fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G,hG,h⟩ := ih (fun j hj => jets j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hj := jets i (Finset.mem_insert_self _ _)
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_succ]
    refine ⟨_,hj.mul hG,fun x => ?_⟩
    refine (abs_add_le _ _).trans ?_
    have hp : |∏ j ∈ s, f j x| ≤ K^s.card := prod_bound s
      (fun j hj => hf j (Finset.mem_insert_of_mem hj) x)
    rw [abs_mul,abs_mul]
    have a₀ := hf i (Finset.mem_insert_self _ _) x
    have a₁ := hg i (Finset.mem_insert_self _ _) x
    have e₀ := mul_le_mul a₁ hp (abs_nonneg _) ((abs_nonneg _).trans a₁)
    have e₁ := mul_le_mul a₀ (h x) (abs_nonneg _) ((abs_nonneg _).trans a₀)
    exact (add_le_add e₀ e₁).trans_eq (by ring)

end QINilpotent.PaperI.Moving
