module

public import QINilpotent.PaperI.PowerReturn.Extend

/-! Varying a spare short direction gives strict power on the entire inner subgroup by its intrinsic word estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable {F : Cocycle μ G d}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {c : ℕ} (C : CentralFiltration e c) (h : F.Marked e S θ)

variable {U : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (mom : ∀ t, PolyMoments μ (rep (θ t)))

include Q C h mom in
theorem whole_gain :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0),
    let b := h.firstMap D C I hn
    let F₀ := residual S θ V C b
    let T := tensor V p
    Vanishes T ⊤ (chain F₀ 1) (chain F₀ 1) → chain F₀ 2 ≤ T.common →
    ∀ y ∈ chain F₀ 1, ∀ x, GainOn (b.D C) (errorSize V (lead T y x) e S θ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill b F₀ T last common y hy x
  obtain ⟨Y,hY⟩ := b.marking_onto V y
  obtain ⟨X,hX⟩ := b.marking_onto V x
  change V.p (avg θ Y.val) = y at hY
  change V.p (avg θ X.val) = x at hX
  have bounds := inner_bounds (D := D) C h mom I V hn
  refine (bounds.length _).strict (C := C) (b.exp_mem C) fun Z hz => ?_
  obtain ⟨n,u,hu,span,ey,ex,ez⟩ := spanning_list Y.property X.property hz
  have hj : V.p (avg θ (u none)) ∈ chain F₀ 1 := by rw [ey,hY]; exact hy
  have hg := physical_gain Q C h mom u I V hn p kill hu span last common hj none (some none)
  dsimp only at hg
  rw [ey,ex,ez,hX,hY] at hg
  exact hg

end QINilpotent.PaperI.Powers
