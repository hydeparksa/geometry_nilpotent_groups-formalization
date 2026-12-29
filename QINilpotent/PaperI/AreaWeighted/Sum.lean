module

public import QINilpotent.PaperI.AreaStationary.Theorem

/-! Finite scalar combinations and the passage from pointwise identities to estimates in all moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X ι : Type*} {B : Set X} {d u : ℝ} {f k : ℕ → X → Hilbert μ}

namespace CostOn

theorem zero : CostOn B d (fun _ _ => (0 : Hilbert μ)) :=
  ⟨_,.const 0 le_rfl,fun _ _ _ => Bound.zero.mono fun _ => by rw [zero_mul]⟩

theorem smul (h : CostOn B d f) (c : ℝ) :
    CostOn B d (fun n x => c • f n x) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨_,hK.scale (abs_nonneg c),fun n x hx =>
    ((b n x hx).smul c).mono fun _ => le_of_eq (mul_assoc _ _ _).symm⟩

theorem sum (s : Finset ι) {x : ι → ℕ → X → Hilbert μ}
    (h : ∀ i ∈ s, CostOn B d (x i)) :
    CostOn B d (fun n y => ∑ i ∈ s, x i n y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem weighted (s : Finset ι) (c : ι → ℝ) {x : ι → ℕ → X → Hilbert μ}
    (h : ∀ i ∈ s, c i ≠ 0 → CostOn B d (x i)) :
    CostOn B d (fun n y => ∑ i ∈ s, c i • x i n y) := by
  refine sum (x := fun i n t => c i • x i n t) s fun i hi => ?_
  by_cases hc : c i = 0
  · simp only [hc,zero_smul]; exact zero
  exact (h i hi hc).smul _

theorem congr_ae (h : CostOn B d f) (hk : ∀ n, ∀ x ∈ B, ⇑(f n x) =ᵐ[μ] ⇑(k n x)) :
    CostOn B d k := h.congr fun n x hx => Lp.ext (hk n x hx)

end CostOn

end QINilpotent.PaperI.Areas
