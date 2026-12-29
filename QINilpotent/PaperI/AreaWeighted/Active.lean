module

public import QINilpotent.PaperI.AreaWeighted.Scalar

/-! Only nonzero terms of a finite expansion need moment estimates. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X ι : Type*} {B : Set X} {d u : ℝ} {f k : ℕ → X → Ω → ℝ}

namespace ScalarCost

theorem div (h : ScalarCost μ B d f) (c : ℝ) :
    ScalarCost μ B d (fun n t ω => f n t ω / c) := by
  simpa only [div_eq_inv_mul] using h.scale c⁻¹

theorem sum (s : Finset ι) {x : ι → ℕ → X → Ω → ℝ}
    (h : ∀ i ∈ s, ScalarCost μ B d (x i)) :
    ScalarCost μ B d (fun n y ω => ∑ i ∈ s, x i n y ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem active (c : ℝ) (h : c ≠ 0 → ScalarCost μ B d f) :
    ScalarCost μ B d (fun n y ω => c * f n y ω) := by
  by_cases hc : c = 0
  · simp only [hc,zero_mul]; exact zero
  exact (h hc).scale c

theorem mul_right (c : ℝ) (h : c ≠ 0 → ScalarCost μ B d f) :
    ScalarCost μ B d (fun n y ω => f n y ω * c) := by
  simpa only [mul_comm c] using active c h

theorem weighted (s : Finset ι) (c : ι → ℝ) {x : ι → ℕ → X → Ω → ℝ}
    (h : ∀ i ∈ s, c i ≠ 0 → ScalarCost μ B d (x i)) :
    ScalarCost μ B d (fun n y ω => ∑ i ∈ s, c i * x i n y ω) :=
  sum (x := fun i n t ω => c i * x i n t ω) s fun i hi => active _ (h i hi)

end ScalarCost

end QINilpotent.PaperI.Areas
