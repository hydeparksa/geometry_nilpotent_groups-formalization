module

public import QINilpotent.PaperI.ChoiceDetection.Hyperplane

/-! One schedule visiting every direction as far out as required. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {ι W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
variable (after : ℕ → ι → Prop) (read : ι → Dual ℝ W) (C : Submodule ℝ W)
    (late : ∀ i j x, i ≤ j → after j x → after i x)
    (large : ∀ v ∉ C, ∀ n : ℕ, ∃ x, after n x ∧ (n : ℝ) < |read x v|)
    (empty : ∃ x, ∀ n, after n x)

include late large empty in
theorem visits (U : Submodule ℝ W) :
    ∃ r : ℕ → ℕ → ι, (∀ i n, after n (r i n)) ∧ ∀ v ∈ U, v ∉ C →
      ∃ i, Tendsto (fun n => |read (r i n) v|) atTop atTop := by
  by_cases h : U ≤ C
  · obtain ⟨x,hx⟩ := empty
    exact ⟨fun _ _ => x,fun _ => hx,fun v hv no => False.elim (no (h hv))⟩
  obtain ⟨B,hB,x,t,d⟩ := hyperplane after read C late large U h
  obtain ⟨r,s,e⟩ := visits B
  let a : ℕ → ℕ → ι := fun i => Nat.casesOn i x r
  refine ⟨a,?_,fun v hv no => ?_⟩
  · rintro (_|i)
    · exact t
    · exact s i
  by_cases b : v ∈ B
  · obtain ⟨i,p⟩ := e v b no
    exact ⟨i+1,p⟩
  · exact ⟨0,d v hv b⟩
termination_by finrank ℝ U
decreasing_by exact Submodule.finrank_lt_finrank_of_lt hB

include late large empty in
theorem schedule :
    ∃ r : ℕ → ℕ → ι, (∀ i n, after n (r i n)) ∧ ∀ s : ℕ → ℕ, (∀ n, n ≤ s n) →
      ∀ v, (∃ K, ∀ n, |read (r n (s n)) v| ≤ K) → v ∈ C := by
  obtain ⟨r,t,d⟩ := visits after read C late large empty ⊤
  refine ⟨fun i => r (Nat.unpair i).1,fun i => t _,fun s hs v h => ?_⟩
  obtain ⟨K,b⟩ := h
  by_contra no
  obtain ⟨i,lim⟩ := d v trivial no
  have far : Tendsto (fun n => s (Nat.pair i n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.right_le_pair i n).trans (hs _)) tendsto_id
  obtain ⟨k,hk⟩ := ((lim.comp far).eventually (eventually_gt_atTop K)).exists
  have le := b (Nat.pair i k)
  simp only [Nat.unpair_pair] at le
  exact le.not_gt hk

end QINilpotent.PaperI.Choices
