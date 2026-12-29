module

public import QINilpotent.PaperII.Leaf.First
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Give the real Grassmannian its quotient topology from independent frames. Any bounded Borel weight extends by zero to the smaller spans that occur when a minor vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module Set MeasureTheory

structure Plane (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (d : ℕ) where
  space : Submodule ℝ W
  dimension : finrank ℝ space = d

namespace Plane
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ}

noncomputable def span (u : {v : Fin d → W // LinearIndependent ℝ v}) : Plane W d :=
  ⟨Submodule.span ℝ (range u.val),by simpa only [Fintype.card_fin] using finrank_span_eq_card u.property⟩

noncomputable instance topology : TopologicalSpace (Plane W d) := .coinduced span inferInstance

noncomputable instance measurableSpace : MeasurableSpace (Plane W d) := borel (Plane W d)

instance borelSpace : BorelSpace (Plane W d) := ⟨rfl⟩

theorem onto [FiniteDimensional ℝ W] (E : Plane W d) : ∃ v, span v = E := by
  let b := finBasisOfFinrankEq ℝ E.space E.dimension
  refine ⟨⟨E.space.subtype ∘ b,b.linearIndependent.map' _ E.space.ker_subtype⟩,?_⟩
  have a : Submodule.span ℝ (range (E.space.subtype ∘ b)) = E.space := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,E.space.map_subtype_top]
  unfold span
  congr

noncomputable def extend (Φ : Plane W d → ℝ) (U : Submodule ℝ W) : ℝ :=
  if h : finrank ℝ U = d then Φ ⟨U,h⟩ else 0

theorem weight [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {Φ : Plane W d → ℝ} (h : Measurable Φ) (b : ∃ M, ∀ P, ‖Φ P‖ ≤ M) :
    Leaf.Weight d (extend Φ) := by
  classical
  obtain ⟨M,hm⟩ := b
  refine ⟨⟨max M 0,fun U => ?_⟩,?_⟩
  · unfold extend
    split
    · exact (hm _).trans (le_max_left _ _)
    · rw [norm_zero]
      exact le_max_right _ _
  let S := {v : Fin d → W | LinearIndependent ℝ v}
  have o : IsOpen S := isOpen_setOfPred_linearIndependent
  have hc : Continuous (span : S → Plane W d) := continuous_coinduced_rng
  have t := (h.comp hc.measurable).dite (g := fun _ => 0) measurable_const o.measurableSet
  convert t using 1
  funext v
  have i : v ∈ S ↔ finrank ℝ (Submodule.span ℝ (range v)) = d := by
    change LinearIndependent ℝ v ↔ _
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_fin,eq_comm]
    rfl
  by_cases z : v ∈ S
  · rw [dite_eq_left z,extend,dite_eq_left (i.mp z)]
    rfl
  · rw [dite_eq_right z,extend,dite_eq_right (mt i.mpr z)]

end Plane
end QINilpotent.PaperII.Audit
