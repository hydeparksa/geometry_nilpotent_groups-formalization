module

public import QINilpotent.PaperI.CentredGauge.Realisation

/-! Changing a marked cocycle using a centred realisation. -/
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
variable {x y : Ω → M} {α β : L →ₗ[ℝ] Values M (Hilbert μ)}
    {N J : Submodule ℝ M}
variable {Z : Change e S d} (h : F.Marked e S Z.θ) (hZ : Realising N Z)

include h hZ

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Realising.gauge : Gauge e h.acts.spatial (rep Z.b) :=
  gauge_of_graph h.strong h.acts.spatial hZ.log Z.log_deriv hZ.deriv

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Realising.changed (Q : Split D) : (h.acts.change Q hZ.log.all).Marked e S Z.ψ :=
  h.change D Q hZ.log.all (fun a => (hZ.deriv a).all)

include D in
omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem Realising.twisted : F.Twisted e (rep Z.b) Z.ψ := by
  obtain ⟨Q⟩ := split_exists D
  exact (hZ.changed D h Q).velocity

include C in
theorem Realising.firstMap :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ I : LieIdeal ℝ M, I.toSubmodule = N → FirstMap e (avg Z.ψ) I := by
  intro _ _ I he
  subst N
  obtain ⟨Q⟩ := split_exists D
  exact (hZ.changed D h Q).firstMap D C I ((concentrated_iff D I).mp hZ.attained)

end Cocycle

end QINilpotent.PaperI.Scaling
