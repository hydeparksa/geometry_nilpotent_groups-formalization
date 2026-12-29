module

public import QINilpotent.PaperI.TransportMonic.Rows

/-! Killing a sum of torsion terms one at a time. The later powers are chosen after the earlier ones have acted. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Estimates

open FiniteType ComplexPair Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α κ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {I Y : α} {x y : Family e μ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]

variable {A B X : L} {a b : ℝ}

theorem torsion_word (h : x ∈ torsion (squareCosts μ) H ν X) (A B : L) (w : List ℝ) :
    operatorWord μ H A B w x ∈ torsion (squareCosts μ) H ν X := by
  induction w with
  | nil => exact h
  | cons c w ih =>
    rw [operatorWord,List.map_cons,List.prod_cons,mul_apply_eq_comp]
    exact torsion_derivative ν (squareCosts μ) H ih _

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem operatorWord_prepend (H : Stratified e δ i c) (A B : L) (a : ℝ)
    (k : ℕ) (w : List ℝ) (x : Family e μ) :
    operatorWord μ H A B (List.replicate k a ++ w) x =
      (D (stratifiedLaw H) (A - a • B) ^ k) (operatorWord μ H A B w x) := by
  rw [operatorWord,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
  rfl

theorem annihilator (s : Finset κ) (u : κ → Family e μ) (r : κ → ℝ)
    (h : x ∈ torsion (squareCosts μ) H ν (A - a • B)) (ha : b ≠ a)
    (m : ∀ j ∈ s, u j ∈ torsion (squareCosts μ) H ν (A - r j • B))
    (hr : ∀ j ∈ s, b ≠ r j) :
    ∃ w : List ℝ, b ∉ w ∧ High (Square μ) ν (operatorWord μ H A B w (x - ∑ j ∈ s, u j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨k,hk⟩ := h
    refine ⟨List.replicate k a,fun hb => ha (List.mem_replicate.mp hb).2,?_⟩
    simpa only [Finset.sum_empty,sub_zero,operatorWord,List.map_replicate,
      List.prod_replicate] using hk
  | insert j s hj ih =>
    obtain ⟨w,hw,q⟩ := ih (fun l hl => m l (Finset.mem_insert_of_mem hl))
      (fun l hl => hr l (Finset.mem_insert_of_mem hl))
    obtain ⟨k,hk⟩ := torsion_word (m j (Finset.mem_insert_self _ _)) A B w
    refine ⟨List.replicate k (r j) ++ w,?_,?_⟩
    · intro hb
      exact (List.mem_append.mp hb).elim
        (fun h => hr j (Finset.mem_insert_self _ _) (List.mem_replicate.mp h).2) hw
    rw [Finset.sum_insert hj,add_comm (u j),← sub_sub,map_sub,operatorWord_prepend,
      operatorWord_prepend]
    exact (q.power_D (squareCosts μ) H (A - r j • B) k).sub (squareCosts μ) hk

end QINilpotent.PaperI.Transport
