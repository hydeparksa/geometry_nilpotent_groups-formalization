module

public import QINilpotent.PaperI.LoopWord.Row

/-! On a commuting rectangle the relative displacement has precisely the second-layer cost. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
variable {ι : Type*} [Fintype ι] (hc : OnCompacts μ F.b)

include Q C h mom hc in
theorem loop_commuting :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0)
      (f : Flag.Frame (tensor V p) ι),
      let b₀ := h.firstMap D C I hn
      let g := fun l => errorSize V l e S θ
      GroupPowers e (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) f
        g (b₀.D C) (b₀.DOver V C (tensor V p).first) →
      ∀ X ∈ FirstMap.inner (avg θ) I,
      ∀ Y ∈ FirstMap.over (avg θ) V (tensor V p).first,
      let l := ((tensor V p).T.flip (V.p (avg θ X))).flip (V.p (avg θ Y))
      let t := threshold (PowerOn (b₀.D C) (g l))
      let s := threshold (PowerOn (b₀.DOver V C (tensor V p).first) (g l))
      (∀ Z ∈ FirstMap.over (avg θ) V (tensor V p).first, e.ad Z (e.ad X Y) = 0) →
      s ≤ t/(1+2*t) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill f b₀ g powers X hX Y hY l t s commute
  apply loop_row Q C h mom hc I V hn p kill f powers 2 ⟨by norm_num,le_rfl⟩ X hX Y hY
  intro Z hZ b _
  rw [drop_two]
  exact relative_commute (commute Z hZ)

end QINilpotent.PaperI.Loops
