module

public import QINilpotent.PaperI.AreaAffine.Translate

/-! Bounded test families on compact parameter sets, including the affine corrections. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {φ : Kernel e} {B : Set G}

variable {X : Type*} {A : Set X} {f k : X → Kernel e}

structure BoundedTests (A : Set X) (f : X → Kernel e) : Prop where
  support : ∃ K : Set L, IsCompact K ∧ ∀ g ∈ A, Supported K (f g)
  bound : ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ g ∈ A, SmallTest b C (f g)

namespace BoundedTests

omit [IsTopologicalGroup G]

theorem fixed (A : Set X) (φ : Kernel e) : BoundedTests A (fun _ => φ) := by
  refine ⟨⟨_,(value_compact φ).isCompact,fun _ _ => Subset.rfl⟩,fun b => ?_⟩
  obtain ⟨C,hC,h⟩ := exists_smallTest φ b
  exact ⟨C,by linarith,fun _ _ => h⟩

theorem add (h : BoundedTests A f) (j : BoundedTests A k) :
    BoundedTests A (fun x => f x + k x) := by
  obtain ⟨K,hK,b⟩ := h.support
  obtain ⟨J,hJ,c⟩ := j.support
  refine ⟨⟨_,hK.union hJ,fun x hx =>
    ((b x hx).mono subset_union_left).add ((c x hx).mono subset_union_right)⟩,fun n => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound n
  obtain ⟨D,hD,hd⟩ := j.bound n
  exact ⟨C+D,by positivity,fun x hx => (hc x hx).add (hd x hx)⟩

theorem neg (h : BoundedTests A f) : BoundedTests A (fun x => -f x) := by
  obtain ⟨K,hK,b⟩ := h.support
  refine ⟨⟨_,hK,fun x hx => (b _ hx).neg⟩,fun n => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound n
  exact ⟨C,hC,fun x hx => (hc x hx).neg⟩

theorem smul [TopologicalSpace X] (h : BoundedTests A f) (hA : IsCompact A)
    {r : X → ℝ} (hr : Continuous r) : BoundedTests A (fun x => r x • f x) := by
  obtain ⟨K,hK,b⟩ := h.support
  obtain ⟨M,hM⟩ := hA.exists_bound_of_continuousOn hr.continuousOn
  refine ⟨⟨_,hK,fun x hx => (b _ hx).smul _⟩,fun n => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound n
  exact ⟨(1+|M|)*C,by positivity,fun x hx => ((hc _ hx).smul _).mono le_rfl
    (mul_le_mul_of_nonneg_right ((hM x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one))) hC.le)⟩

theorem sum {ι : Type*} {F : ι → X → Kernel e} (s : Finset ι)
    (h : ∀ j ∈ s, BoundedTests A (F j)) : BoundedTests A (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fixed _ _
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

end BoundedTests

end QINilpotent.PaperI.Areas
