module

public import QINilpotent.PaperI.LoopMark.Growth
public import QINilpotent.PaperI.LoopLength.Slope

/-! Initial power one and vanishing linear drift for a physical second row on a derived flow. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G L H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart H M} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (e : ExpChart G L) (F : Cocycle μ G d) (r : L →ₗ[ℝ] M)
    (v : M →ₗ[ℝ] U) (s : U →ₗ[ℝ] M) (l : Dual ℝ M)

noncomputable def price (g : G) (p : ℝ≥0∞) := lpNorm (raw e F r v s l g) p μ

section Actual
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable (hc : OnCompacts μ F.b)

include C h mom hc in
theorem raw_derived :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (A : SecondMark e I (avg θ)) (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (x : U) (Y : L), Y ∈ derived e (FirstMap.inner (avg θ) I) →
      let w := price e F A.ref V.p V.s (secondRow V p x)
      RayPower e w Y 1 ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, w (e.exp (t • Y)) 2 ≤ ε * t) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn A p kill x Y hY w
  let b := h.firstMap D C I hn
  obtain ⟨hb,hl⟩ := raw_growth D C h mom hc I V hn A b p kill x
  refine ⟨?_,little_derived C (b.exp_mem C) (w := w) hY hl⟩
  have hh := power_derived C (b.exp_mem C) hY (by norm_num : (0:ℝ) ≤ 2) hb
  norm_num at hh
  exact hh

end Actual

end QINilpotent.PaperI.Loops
