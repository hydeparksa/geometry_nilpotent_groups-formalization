module

public import QINilpotent.PaperI.AuditChoice.Scalar

/-! Paper I §21. The complete affine space and every prescribed slice, on one sequence of increasing scalar projections. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices.Entry
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {P : ℕ → Hilbert μ →L[ℝ] Hilbert μ}

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (d : Entry e S W) (A : Exhaustion e S)
    (hS : Stationary S) (law : smoothLaw e)

include hS law in
theorem scalar_choices :
    ∃ P : ℕ → Hilbert μ →L[ℝ] Hilbert μ, ScalarCuts e S P ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      ∀ y, ((∃ R, d.PartialValue R y) ↔ y ∈ A.values d.field d.constant) ∧
        (y ∈ A.values d.field d.constant ↔ d.PartialValue P y) := by
  obtain ⟨M,hM,mono,h⟩ := d.all_choices A
  have hp := hM.scalarCuts hS
  refine ⟨_,hp,?_,fun y => ⟨?_,?_⟩⟩
  · simpa only [projection_range] using mono
  · rw [← (h y).1]
    constructor
    · rintro ⟨R,a⟩
      have hR : ScalarCuts e S R := a.choose
      obtain ⟨Λ,ex,r⟩ := (d.partial_iff hR).mp a
      exact ⟨_,Λ,hR.common hS law,ex,r⟩
    rintro ⟨R,Λ,hR,ex,r⟩
    refine ⟨_,(d.partial_iff (hR.scalarCuts hS)).mpr ⟨Λ,ex,?_⟩⟩
    rw [projection_space,r]
  rw [d.partial_iff hp,projection_space]
  exact (h y).2

include hS law in
theorem scalar_equations :
    ∃ P : ℕ → Hilbert μ →L[ℝ] Hilbert μ, ScalarCuts e S P ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      ∀ y, ((∃ R, d.PartialValue R y) ↔ d.PartialValue P y) ∧
        (d.PartialValue P y ↔
          ∀ l : Dual ℝ W, Summable (A.variation (fun M => l (d.field M))) →
            l y = l d.constant + ∑' i, l (d.field (A.band i))) := by
  obtain ⟨P,hP,hmono,h⟩ := d.scalar_choices A hS law
  exact ⟨P,hP,hmono,fun y => ⟨(h y).1.trans (h y).2,
    (h y).2.symm.trans (A.mem_values d.readable)⟩⟩

include hS law in
theorem scalar_slice {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : W →ₗ[ℝ] V) :
    ∃ P : ℕ → Hilbert μ →L[ℝ] Hilbert μ, ScalarCuts e S P ∧
      Monotone (fun j => (P j).toLinearMap.range) ∧
      ∀ x y, ((∃ R, d.PartialValue R y ∧ p y = x) ↔ y ∈ slice (A.values d.field d.constant) p x) ∧
        (y ∈ slice (A.values d.field d.constant) p x ↔ d.PartialValue P y ∧ p y = x) := by
  obtain ⟨P,hP,hmono,h⟩ := d.scalar_choices A hS law
  refine ⟨P,hP,hmono,fun x y => ?_⟩
  rw [exists_and_right,(h y).1]
  exact ⟨Iff.rfl,and_congr_left' (h y).2⟩

end QINilpotent.PaperI.Choices.Entry
