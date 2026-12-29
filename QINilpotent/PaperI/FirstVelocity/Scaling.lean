module

public import QINilpotent.PaperI.FirstVelocity.Centred

/-! Intrinsic scaling applied to a stationary logarithmic velocity. -/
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

namespace Cocycle
variable (F : Cocycle μ G d)
variable {F} [IsProbabilityMeasure μ]
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    (v : F.Velocity e θ) (r : F.Acts S)
    (strong : S.Strong)
variable [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)

include v r strong

theorem Velocity.first (hc : ∀ u a, errorForm Q θ u a ∈ (Space.fixed S ⊤).Wᗮ) :
    F.FirstVelocity P Q (marking Q θ) S (errorForm Q θ) where
  source := v.source Q r strong P
  target := fun _ => Q.pr_pr 0 _
  realise := r
  all := v.error_all Q
  centred := hc
  integrated := v.integrated Q r strong

theorem Velocity.ergodic (hS : Stationary S) :
    F.FirstVelocity P Q (marking Q θ) S (errorForm Q θ) :=
  v.first Q r strong P fun u a => fluct_zero hS (θ a) (u.comp (Q.pr 0))

theorem Velocity.scaling (hS : Stationary S) (hj : F.Joint) :
    ∃ Φ, F.GradedLimit P Q (marking Q θ) Φ :=
  (v.ergodic Q r strong P hS).conclusion strong (F.bounds Q e hj)

end Cocycle

end QINilpotent.PaperI.Scaling
