module

public import QINilpotent.PaperI.GaugeVelocity.Formula

/-! Composition of shifts for measurable representatives, with endpoint-dependent null sets. -/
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
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable [IsProbabilityMeasure μ]
namespace Cocycle
variable {F : Cocycle μ G d} (r : F.Acts S)

include r
omit [IsProbabilityMeasure μ] [IsTopologicalGroup H] [TopologicalSpace G]

theorem Acts.shift_real (b : Values M (Hilbert μ)) (g : G) :
    Realises ((S.T g).toLinearMap.comp b) (fun ω => rep b (F.shift g ω)) :=
  fun l => (r _ _).trans ((F.mp g).quasiMeasurePreserving.ae_eq_comp (rep_real b l))

theorem Acts.rebase (b : Values M (Hilbert μ)) (g k : G) :
    (fun ω => rep b (F.shift (g*k) ω)) =ᵐ[μ]
      fun ω => rep b (F.shift k (F.shift g ω)) := by
  apply (r.shift_real b (g*k)).unique
  intro l
  change ⇑(S.T (g*k) (b l)) =ᵐ[μ] _
  rw [S.mul]
  exact (r _ _).trans ((F.mp g).quasiMeasurePreserving.ae_eq_comp (r.shift_real b k l))

end Cocycle

end QINilpotent.PaperI.Scaling
