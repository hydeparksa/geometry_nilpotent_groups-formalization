module

public import QINilpotent.PaperI.RegularHull.Stationary
public import QINilpotent.PaperI.MarkedConclusion.Theorem
public import QINilpotent.PaperI.MarkedConclusion.Ideal

/-! Marked rigidity for a general jointly measurable regular ergodic hull. The velocity is identified with the given differential before choosing cuts. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark Scaling Geometry
open scoped Pointwise ENNReal RealInnerProductSpace

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G H M : Type*} [Group G] [MetricSpace G]
    [Group H] [MetricSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
namespace RegularHull
variable (T : RegularHull μ e d)
variable [IsIsometricSMul H H] [IsTopologicalGroup H] [FiniteDimensional ℝ M]
    (v : Subdivision H) {m : ℕ} (D : CentralFiltration d m)
variable [FiniteDimensional ℝ L]
variable [IsIsometricSMul G G] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c) (u : Subdivision G)
universe w
variable (FR : Estimates.Heat.Input.{0,w})
include u v C D FR
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem th_main :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ),
      (∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a)) ∧
      (∃ P : ℕ → Space T.shift.koopman, Common e P) ∧
      ∀ P : ℕ → Space T.shift.koopman, Common e P →
        ∀ O : Ordinary d V W, Function.Surjective O.p →
          (∀ y, O.p y = 0 → y ∈ series D 1) → Cocycle.Rigidity C O P θ := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨θ,eq,h,mom⟩ := T.marked v D C u
  obtain ⟨J,qi⟩ := T.words v u
  refine ⟨θ,eq,h.cuts C,fun P hP O hp ker => ?_⟩
  exact h.th_main Q C mom (T.regular v D Q) (u.compact 1) (unit_nhds G)
    (v.compact 1) (unit_nhds H) qi (T.on_compacts v) T.log_zero FR O hP hp ker

open Detection in
theorem intro_ideal :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∃ I : LieIdeal ℝ M, (T.data v).Least e T.shift.koopman I.toSubmodule ∧
      Central I ∧ Detection.fourth I = ⊥ := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨Q⟩ := split_exists D
  obtain ⟨θ,_,h,mom⟩ := T.marked v D C u
  obtain ⟨J,qi⟩ := T.words v u
  exact h.intro_ideal Q C mom (T.regular v D Q) (u.compact 1) (unit_nhds G)
    (v.compact 1) (unit_nhds H) qi (T.on_compacts v) T.log_zero FR

end RegularHull

end QINilpotent.PaperI.Hull
