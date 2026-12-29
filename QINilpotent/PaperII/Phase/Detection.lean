module

public import QINilpotent.PaperII.Phase.Sign

/-! A function is detected if its values are determined by
finitely many positive coordinates. Only point separation is needed,
without any regularity of the recovering function. -/
@[expose] public section
namespace QINilpotent.PaperII.Phase
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial
open QINilpotent.PaperII.Fibres Graph PlaneCR Complex
open scoped RealInnerProductSpace InnerProduct
open Plane
open scoped ComplexConjugate

variable {p q f g h : ℂ → ℂ} {s : Set ℂ} {x y : ℂ} {ι : Type*}

def Detected {α : Type*} (s : Set ℂ) (u : ℂ → α) : Prop :=
  ∃ S : Set (ℂ → ℂ), S.Finite ∧ (∀ f ∈ S, Positive s f) ∧
    ∀ x y, (∀ f ∈ S, f x = f y) → u x = u y

def Tracked (s : Set ℂ) (h : ℂ → ℂ) : Prop :=
  LocallyLipschitz h ∧ Detected s h

theorem Detected.pair {α β γ : Type*} {a : ℂ → α} {b : ℂ → β} (u : Detected s a)
    (v : Detected s b) (m : α → β → γ) : Detected s (fun z => m (a z) (b z)) := by
  obtain ⟨S,j,r,t⟩ := u
  obtain ⟨T,k,d,e⟩ := v
  refine ⟨S ∪ T,j.union k,fun _ w => Or.elim w (r _) (d _),fun x y l => ?_⟩
  dsimp only
  rw [t x y (fun _ z => l _ (.inl z)),e x y (fun _ z => l _ (.inr z))]

theorem Detected.family [Finite ι] {α β : Type*} {a : ι → ℂ → α} {u : ℂ → β}
    (b : ∀ i, Detected s (a i)) (c : ∀ x y, (∀ i, a i x = a i y) → u x = u y) :
    Detected s u := by
  unfold Detected at b
  choose S j r t using b
  refine ⟨⋃ i, S i,finite_iUnion j,fun f m => ?_,fun x y h => ?_⟩
  · obtain ⟨i,n⟩ := mem_iUnion.mp m
    exact r i f n
  exact c x y fun i => t i x y fun f d => h _ (mem_iUnion.mpr ⟨i,d⟩)

theorem Positive.tracked (a : Positive s h) : Tracked s h :=
  ⟨a.1,{h},finite_singleton _,by simpa using a,fun _ _ d => d _ (mem_singleton _)⟩

theorem Negative.tracked (a : Negative s h) : Tracked s h := by
  refine ⟨a.1,{fun z => conj (h z)},finite_singleton _,?_,fun x y d => ?_⟩
  · simpa using a.conjugate_pos
  exact (starRingEnd ℂ).injective (d _ (mem_singleton _))

theorem Tracked.mul (a : Tracked s f) (b : Tracked s g) :
    Tracked s (fun z => f z * g z) := ⟨Primitive.product a.1 b.1,a.2.pair b.2 (· * ·)⟩

theorem Tracked.sub (a : Tracked s f) (b : Tracked s g) :
    Tracked s (fun z => f z - g z) := ⟨a.1.sub b.1,a.2.pair b.2 (· - ·)⟩

theorem Tracked.add (a : Tracked s f) (b : Tracked s g) :
    Tracked s (fun z => f z + g z) := ⟨a.1.add b.1,a.2.pair b.2 (· + ·)⟩

end QINilpotent.PaperII.Phase
