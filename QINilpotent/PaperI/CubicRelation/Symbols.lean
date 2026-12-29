module

public import QINilpotent.PaperI.CubicRelation.Layers

/-! The first four intrinsic layer maps read exactly the corresponding symbols. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {R M : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {K : Subgroup R}
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

theorem matched_layers :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule),
      let layers := fun j => (series (restrict Q mK) j).map I.toSubmodule.subtype
      layers 0 = I.toSubmodule ∧ layers 1 = (second I).toSubmodule ∧
      layers 2 = (third I).toSubmodule ∧ layers 3 = (fourth I).toSubmodule ∧
      layers 4 = (fifth I).toSubmodule := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I mK layers
  have h : layers 0 = I.toSubmodule := by
    change Submodule.map I.toSubmodule.subtype ⊤ = I.toSubmodule
    rw [Submodule.map_top,Submodule.range_subtype]
  have h₁ := next_term Q 0 I I mK h
  have h₂ := next_term Q 1 I (second I) mK h₁
  have h₃ := next_term Q 2 I (third I) mK h₂
  exact ⟨h,h₁,h₂,h₃,next_term Q 3 I (fourth I) mK h₃⟩

theorem detects_piece (j : ℕ) :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I N J : LieIdeal ℝ M) (mK : d.matches K I.toSubmodule),
      (series (restrict Q mK) j).map I.toSubmodule.subtype = N.toSubmodule →
      (series (restrict Q mK) (j+1)).map I.toSubmodule.subtype = J.toSubmodule →
      ∀ p : Piece N J Z, Detects (restrict Q mK) j (p.p.comp I.toSubmodule.subtype) := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  intro _ _ I N J mK h k p
  refine ⟨fun x hx => p.kill _ (k.le (Submodule.mem_map_of_mem hx)),fun x hx h₀ => ?_⟩
  have hz := (p.zero x.val (h.le (Submodule.mem_map_of_mem hx))).mp h₀
  obtain ⟨y,hy,he⟩ := k.ge hz
  exact (I.toSubmodule.subtype_injective he) ▸ hy

end QINilpotent.PaperI.Geometry
