module

public import QINilpotent.PaperI.CommutatorPower.Half

/-! The first marking of every marked cocycle has exactly the derived algebra as kernel. -/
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
variable (Q : Split D) (h : F.Marked e S θ)

include C h in
theorem Marked.first_kernel (x : L) : Q.project 0 (mean μ (θ x)) = 0 ↔ x ∈ series C 1 := by
  obtain ⟨P⟩ := split_exists C
  have v := h.velocity.ergodic Q h.acts h.strong P h.stationary
  obtain ⟨Φ,s⟩ := v.conclusion h.strong h.bounded
  have hs : ∀ y, ∃ x, marking Q θ x = Q.pr 0 y := by
    intro y
    obtain ⟨a,ha⟩ := h.onto y
    rw [derived_top D,Q.mem_iff] at ha
    have he := ha 0 (by decide)
    rw [map_sub,sub_eq_zero] at he
    exact ⟨a,he.symm⟩
  rw [Q.project_zero]
  exact s.ker (s.iso h.dims hs).1 x

end Cocycle

end QINilpotent.PaperI.Scaling
