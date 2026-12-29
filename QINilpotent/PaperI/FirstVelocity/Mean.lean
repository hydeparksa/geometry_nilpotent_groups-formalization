module

public import QINilpotent.PaperI.FirstVelocity.Segment

/-! The mean on abelianisations is multiplicative in logarithmic coordinates. -/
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

include v r strong

theorem Velocity.row_mean (u : Dual ℝ M) (g : G) :
    ⟪ones μ,F.row (u.comp (Q.pr 0)) g⟫ =
      u (Q.pr 0 (((mean μ).comp θ) (e.exp.symm g))) := by
  let l := u.comp (Q.pr 0)
  rw [v.integral Q r strong]
  change innerSL ℝ (ones μ) (∫ t : ℝ in 0..1, Scalar.segment e S (θ.flip l) (e.exp.symm g) t) =
    l (mean μ (θ (e.exp.symm g)))
  rw [← (innerSL ℝ (ones μ)).intervalIntegral_comp_comm
    ((Scalar.segment_cont strong _).intervalIntegrable _ _),mean_apply]
  simp only [Scalar.segment,innerSL_apply_apply,S.adj,r.fixed,LinearMap.flip_apply]
  simp

theorem Velocity.mean_add (g k : G) :
    Q.pr 0 (((mean μ).comp θ) (e.exp.symm (g*k))) =
      Q.pr 0 (((mean μ).comp θ) (e.exp.symm g)) + Q.pr 0 (((mean μ).comp θ) (e.exp.symm k)) := by
  apply (evalEquiv ℝ M).injective
  apply LinearMap.ext
  intro u
  change u _ = u (_ + _)
  rw [map_add,← v.row_mean Q r strong,← v.row_mean Q r strong,← v.row_mean Q r strong,
    r.increment Q,inner_add_right,S.adj,r.fixed]

end Cocycle

end QINilpotent.PaperI.Scaling
