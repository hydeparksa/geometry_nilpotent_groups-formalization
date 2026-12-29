module

public import QINilpotent.PaperI.WordComparison.Layers

/-! Fixedness of the stable subspace gives a single strict saving in all quotient directions. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open Cuts PaperII Detection Mark Scaling Filter Topology MeasureTheory PaperII.Weak
open scoped NNReal ENNReal Pointwise

universe u
variable {Ω T : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A R M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {d : ExpChart R M} {m : ℕ} (Q : CentralFiltration d m)
    {a : ExpChart A T} {n : ℕ} (P : CentralFiltration a n)
    {F : Cocycle μ A d} {S : Action A (Hilbert μ)}
    {θ : T →ₗ[ℝ] Values M (Hilbert μ)}
    {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

variable [FiniteDimensional ℝ U] (h : F.Marked a S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))

include h mom P

theorem stable_gain :
    let _ := ExpChart.lieRing Q.smooth
    let _ := ExpChart.lieAlgebra Q.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (hn : Attains I θ),
      let b := h.firstMap Q P I hn
      let E := stable (residual S θ V P b)
      ModGain (b.DOver V P E) (fun l => errorSize V l a S θ) E := by
  let _ := ExpChart.lieRing Q.smooth
  let _ := ExpChart.lieAlgebra Q.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence Q
  intro _ _ I V hn b E
  have mc := h.mc Q P
  obtain ⟨R⟩ := Mark.transport P Q h.stationary I V mc hn
  apply (residual_least h.stationary P.smooth mc hn V R h.strong P b h.acts.spatial
    (Cocycle.eta_moments Q mom V.p) E E).mpr
  exact (stable_fixed (residual_mono (S := S) V P b)).le

end QINilpotent.PaperI.Geometry
