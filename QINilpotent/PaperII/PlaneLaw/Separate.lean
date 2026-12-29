module

public import QINilpotent.PaperII.PlaneLaw.Extend

/-! Countably many projection events separate the derivative planes. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}
variable {f : E → V} {k : ℝ≥0} {β : Form V d}
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {χ : E → ℝ} {v : Fin (d+1) → E} {x : E}
variable {ε : ℝ} {D : Set E}
variable [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    [MeasurableSpace V] [BorelSpace V] {K : Set (V →L[ℝ] V)}

omit [BorelSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem separate (h : ∀ K : Set (V →L[ℝ] V), MeasurableSet K →
    ∃ c : ℝ, ∀ᵐ z ∂μ, (entry f ⁻¹' K).indicator (1 : E → ℝ) z = c) :
    ∃ S, ∀ᵐ z ∂μ, plane f z = S := by
  obtain ⟨C,a,c,t⟩ := exists_countable_separating (V →L[ℝ] V) MeasurableSet univ
  let : Countable C := a.to_subtype
  choose r u using fun K : C => h K.val (c _ K.property)
  have w := ae_all_iff.mpr u
  obtain ⟨x,b⟩ := w.exists
  refine ⟨plane f x,?_⟩
  filter_upwards [w] with y m
  have e : entry f y = entry f x := by
    refine t _ (mem_univ _) _ (mem_univ _) ?_
    intro K k
    have q := (m ⟨K,k⟩).trans (b ⟨K,k⟩).symm
    change y ∈ entry f ⁻¹' K ↔ x ∈ entry f ⁻¹' K
    by_cases g : y ∈ entry f ⁻¹' K <;> by_cases l : x ∈ entry f ⁻¹' K <;>
      simp [g,l] at q ⊢
  exact faithful e

namespace Chart

theorem all (j : ClosedGroup J) (l : LipschitzWith k f)
    (s : ∀ᵐ z ∂μ, plane f z ∈ orbit J R)
    (m : Submodule.span ℝ (axes J B R) = R) (n : finrank ℝ R = finrank ℝ B + 1)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V} (h : Chart J R B P F) (α : Form V (finrank ℝ B)) :
    α ∈ tested μ l (finrank ℝ B) :=
  extend_test l (s.mono fun _ a => on_plane (h.tests j l s) m n a α)

end Chart

end QINilpotent.PaperII.PlaneTest
