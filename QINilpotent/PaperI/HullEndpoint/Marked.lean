module

public import QINilpotent.PaperI.HullMeasure.Ergodic
public import QINilpotent.PaperI.HullVelocity.Regular

/-! The hull yields a stationary first marking. The graded comparison is applied with the common word constants of the closed family. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

open Geometry

universe u
variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {L : Type u} {M : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M}
variable [IsTopologicalGroup G] [IsTopologicalGroup H]
    {B : Set G} {R : Set H}
variable [FiniteDimensional ℝ M] {c m : ℕ} (C : CentralFiltration e c) (D : CentralFiltration d m)
    (b₀ : IsCompact B) (b₁ : B ∈ 𝓝 (1:G)) (r₀ : IsCompact R) (r₁ : R ∈ 𝓝 (1:H))

namespace Family
variable (T : Family e d B R) {Ω : Type u} [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    (π : Ω ≃ₜ T.carrier) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (inv : (T.motion π).Invariant μ) (erg : (T.motion π).Ergodic μ)

include C D b₀ b₁ r₀ r₁ erg in
theorem marked :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ),
      (T.data π inv).Marked e inv.koopman θ ∧ ∀ a, PolyMoments μ (rep (θ a)) := by
  obtain ⟨θ,v,mom⟩ := T.velocity π inv
  obtain ⟨P⟩ := split_exists C
  obtain ⟨Q⟩ := split_exists D
  have act := T.acts π inv
  have stat := inv.stationary erg
  have j := T.joint π inv
  obtain ⟨Φ,s⟩ := v.scaling Q act inv.strong P stat j
  have w := ae_of_all μ (T.word π inv)
  exact ⟨θ,⟨v,act,inv.strong,stat,(T.data π inv).bounds Q e j,
    s.limit.dimension b₀ b₁ r₀ r₁ w, by
      rw [Cocycle.derived_top D]
      exact s.first_onto (s.limit.surjective b₀ b₁ r₀ r₁ w)⟩,mom⟩

end Family

end QINilpotent.PaperI.Hull
