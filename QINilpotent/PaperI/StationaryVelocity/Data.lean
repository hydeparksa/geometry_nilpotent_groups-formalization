module

public import QINilpotent.PaperI.SpatialFourth.Action

/-! The stationary data used after applying the ambient metric comparison. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
variable [IsProbabilityMeasure μ]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
namespace Cocycle
variable {F : Cocycle μ G d}

structure Marked (F : Cocycle μ G d) (e : ExpChart G L) (S : Action G (Hilbert μ))
    (θ : L →ₗ[ℝ] Values M (Hilbert μ)) : Prop where
  velocity : F.Velocity e θ
  acts : F.Acts S
  strong : S.Strong
  stationary : Stationary S
  bounded : F.LocallyBounded
  dims : finrank ℝ L = finrank ℝ M
  onto : ∀ y, ∃ x, y - mean μ (θ x) ∈ derived d ⊤

variable (h : F.Marked e S θ)
include h C

theorem Marked.mc :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    MC e S θ :=
  h.velocity.mc D h.acts h.strong C.smooth

theorem Marked.cuts : ∃ P : ℕ → Space S, Common e P := exists_common C h.strong

omit h C [FiniteDimensional ℝ M] in
theorem derived_top : derived d ⊤ = series D 1 := by
  rw [series_succ,derived]
  congr 1
  ext z
  exact ⟨fun ⟨x,_,y,_,he⟩ => ⟨x,y,Submodule.mem_top,he⟩,
    fun ⟨x,y,_,he⟩ => ⟨x,Submodule.mem_top,y,Submodule.mem_top,he⟩⟩

end Cocycle

end QINilpotent.PaperI.Scaling
