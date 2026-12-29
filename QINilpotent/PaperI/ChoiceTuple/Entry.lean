module

public import QINilpotent.PaperI.ChoiceTuple.Primitive

/-! Package the fixed part and the cut-dependent part of a datum. Every entry uses the same scalar extension. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {F D : Space S → W}

structure Entry (e : ExpChart G L) (S : Action G E) (W : Type*) [AddCommGroup W] [Module ℝ W] where
  constant : W
  field : Space S → W
  readable : Readable e field

namespace Entry

def map (d : Entry e S W) (p : W →ₗ[ℝ] U) : Entry e S U :=
  ⟨p d.constant,fun M => p (d.field M),d.readable.map p⟩

def prod (d : Entry e S W) (b : Entry e S U) : Entry e S (W × U) :=
  ⟨(d.constant,b.constant),fun M => (d.field M,b.field M),d.readable.prod b.readable⟩

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

def tuple (d : ∀ i, Entry e S (V i)) : Entry e S (∀ i, V i) :=
  ⟨fun i => (d i).constant,fun M i => (d i).field M,Readable.tuple fun i => (d i).readable⟩

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ U] [∀ i, FiniteDimensional ℝ (V i)]
    (P : ℕ → Space S) (Λ : Dual ℝ (ℕ → ℝ))

noncomputable def value (d : Entry e S W) := d.constant + vectorLimit Λ (d.field ∘ P)

theorem eval (d : Entry e S W) (l : Dual ℝ W) :
    l (d.value P Λ) = l d.constant + Λ (fun n => l (d.field (P n))) := by
  rw [value,map_add,vectorLimit_eval]
  rfl

theorem natural (d : Entry e S W) (p : W →ₗ[ℝ] U) :
    p (d.value P Λ) = (d.map p).value P Λ := by
  rw [value,map_add,limit_map]
  rfl

theorem prod_value (d : Entry e S W) (b : Entry e S U) :
    (d.prod b).value P Λ = (d.value P Λ,b.value P Λ) :=
  Prod.ext ((d.prod b).natural P Λ (LinearMap.fst ℝ W U))
    ((d.prod b).natural P Λ (LinearMap.snd ℝ W U))

theorem tuple_value (d : ∀ i, Entry e S (V i)) (i : ι) :
    (tuple d).value P Λ i = (d i).value P Λ :=
  (tuple d).natural P Λ (LinearMap.proj i)

end Entry

end QINilpotent.PaperI.Choices
