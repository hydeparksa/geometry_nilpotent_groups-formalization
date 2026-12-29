module

public import QINilpotent.PaperI.ExteriorSelect.Bottom

/-! The intrinsic graded comparison identifies the vanishing
first marking with membership in the derived subalgebra. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry Ordered Loops
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

include C h in
omit [FiniteDimensional ℝ U] in
theorem inner_derived :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (_hn : Attains I θ),
    ∀ a ∈ FirstMap.inner (avg θ) I,
      V.p (avg θ a) = 0 ↔ a ∈ derived e (FirstMap.inner (avg θ) I) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn a ha
  let b := h.firstMap D C I hn
  let N := FirstMap.inner (avg θ) I
  have hi : d.ideal I.toSubmodule := fun _ _ ht => I.lie_mem ht
  have mK : d.matches (D.subgroup hi.closedUnder) I.toSubmodule := D.exp_mem hi.closedUnder
  have mJ : e.matches (b.D C) N := b.exp_mem C
  obtain ⟨A⟩ := split_exists (restrict C mJ)
  obtain ⟨F⟩ := split_exists (restrict D mK)
  obtain ⟨_,cuts⟩ := h.cuts C
  obtain ⟨_,_,_,_,compare⟩ :=
    h.velocity.grinner C D h.acts h.strong h.bounded h.stationary cuts h.dims
      I (h.mc D C) hn b mK A F
  have eq := compare ⟨a,ha⟩
  rw [derived_eq D] at eq
  exact (V.zero _ ha).trans eq

end Exterior

end QINilpotent.PaperI
