module

public import QINilpotent.PaperI.ChoiceTuple.Entry

/-! One affine space for every tuple, including tuples of maps with different codomains. -/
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

namespace Entry
variable [FiniteDimensional ℝ W] (d : Entry e S W)

theorem all_choices (A : Exhaustion e S) :
    ∃ P : ℕ → Space S, Common e P ∧ Monotone (fun j => (P j).W) ∧
      ∀ y, ((∃ (R : ℕ → Space S) (Λ : Dual ℝ (ℕ → ℝ)),
          Common e R ∧ Extends Λ ∧ d.value R Λ = y) ↔
        y ∈ A.values d.field d.constant) ∧
      (y ∈ A.values d.field d.constant ↔
        ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ d.value P Λ = y) := by
  obtain ⟨P,hP,mono,h⟩ := A.th_allchoices d.readable
  refine ⟨P,hP,mono,fun y => ⟨?_,(h d.constant y).2⟩⟩
  rw [← (h d.constant y).1]
  exact ⟨fun ⟨R,Λ,r,a,b⟩ => ⟨R,r,Λ,a,b⟩,fun ⟨R,r,Λ,a,b⟩ => ⟨R,Λ,r,a,b⟩⟩

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]

theorem intro_choices [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (strong : S.Strong) (D : ∀ i, Entry e S (V i)) :
    ∃ (B : AffineSubspace ℝ (∀ i, V i)) (P : ℕ → Space S), (B : Set (∀ i, V i)).Nonempty ∧
      Common e P ∧ Monotone (fun j => (P j).W) ∧
      ∀ y, ((∃ (R : ℕ → Space S) (Λ : Dual ℝ (ℕ → ℝ)),
          Common e R ∧ Extends Λ ∧ ∀ i, (D i).value R Λ = y i) ↔ y ∈ B) ∧
        (y ∈ B ↔ ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ ∀ i, (D i).value P Λ = y i) := by
  obtain ⟨A⟩ := exhaustion C strong
  obtain ⟨P,hP,mono,h⟩ := (tuple D).all_choices A
  refine ⟨_,P,A.values_nonempty (tuple D).field (tuple D).constant,hP,mono,fun y => ?_⟩
  have eq (R : ℕ → Space S) (Λ : Dual ℝ (ℕ → ℝ)) :
      (tuple D).value R Λ = y ↔ ∀ i, (D i).value R Λ = y i := by
    rw [funext_iff]
    simp only [tuple_value]
  simpa only [eq] using h y

end Entry

end QINilpotent.PaperI.Choices
