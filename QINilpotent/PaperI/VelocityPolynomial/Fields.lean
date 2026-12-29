module

public import QINilpotent.PaperI.VelocityPolynomial.Continuity

/-! Convergence of a velocity with a moving argument and of a translated velocity. -/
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
variable {F : Cocycle μ G d} (v : F.Velocity e θ)
variable (r : F.Acts S) (strong : S.Strong) {I : Type*} {l : Filter I}

include v

omit [IsTopologicalGroup H] in
theorem Velocity.moves [FiniteDimensional ℝ L] {w : I → L} {a : L} (t : Tendsto w l (𝓝 a)) :
    Approaches μ l (fun i => rep (θ (w i))) (rep (θ a)) := by
  apply Approaches.coordinates
  intro u
  have hh := row_continuity (α := θ.flip u) (fun x => v.all x u) t
  exact hh.congr (Eventually.of_forall fun _ => rep_real _ _) (rep_real _ _)

include r strong in
omit [IsTopologicalGroup H] in
theorem Velocity.shifts {g : I → G} (t : Tendsto g l (𝓝 1)) (b : L) :
    Approaches μ l (fun i ω => rep (θ b) (F.shift (g i) ω)) (rep (θ b)) := by
  apply Approaches.coordinates
  intro u
  have hh := r.spatial.continuous_at_one strong (v.all b u) t
  exact hh.congr (Eventually.of_forall fun i => r.shift_real (θ b) (g i) u) (rep_real _ _)

end Cocycle

end QINilpotent.PaperI.Scaling
