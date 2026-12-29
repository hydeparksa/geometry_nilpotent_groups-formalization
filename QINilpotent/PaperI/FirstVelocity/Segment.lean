module

public import QINilpotent.PaperI.FirstVelocity.Increment

/-! Integrating the translated derivative on the first layer. -/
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

include v r

theorem Velocity.line (u : Dual ℝ M) (a : L) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F.row (u.comp (Q.pr 0)) (e.exp (t • a)))
      (S.T (e.exp (s • a)) (θ a (u.comp (Q.pr 0)))) s := by
  have hh := (S.T (e.exp (s • a))).hasFDerivAt.comp_hasDerivAt 0
    (v.origin a (u.comp (Q.pr 0)))
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simpa only [Function.comp_def,zero_add,zero_smul,e.zero,F.row_one,map_zero,sub_zero,
    e.line,r.increment Q,add_sub_cancel_left] using hh

theorem Velocity.integral (strong : S.Strong) (u : Dual ℝ M) (g : G) :
    F.row (u.comp (Q.pr 0)) g = Scalar.integral e S (θ.flip (u.comp (Q.pr 0))) g := by
  obtain ⟨a,rfl⟩ := e.exp.surjective g
  let l := u.comp (Q.pr 0)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => v.line Q r u a s) ((Scalar.segment_cont (α := θ.flip l) strong a).intervalIntegrable 0 1)
  rw [one_smul,zero_smul,e.zero,F.row_one,sub_zero] at he
  rw [Scalar.integral,e.exp.symm_apply_apply]
  exact he.symm

end Cocycle

end QINilpotent.PaperI.Scaling
