module

public import QINilpotent.PaperI.BoxVariation.Witness

/-! Both the interpolant and the divided displacement take values in the chosen complement of the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
namespace Record
variable (z : Record f M U Q κ σ C n)
variable {a h ρ E : ℝ}

omit [FiniteDimensional ℝ V]

theorem clean_X (y : G) : clean f (z.X y) = z.X y := by
  rw [X,M.box_eq f U _ _ z.range.rpos,← (clean_block f).stretch_apply,clean_idem]

theorem clean_A (v : V) : clean f (z.A v) = z.A v := by
  have t : (clean f).comp z.A = z.A := by
    refine f.e.ext fun j => ?_
    change clean f (fit f H.horizontal z.X _) = fit f H.horizontal z.X _
    rw [fit,interpolate_eval,← (clean_block f).piece_apply,z.clean_X]
  exact LinearMap.congr_fun t v

theorem clean_u (y : G) : clean f (z.u y) = z.u y := by
  rw [u,map_smul,map_sub,z.clean_X,z.clean_A]

end Record

end QINilpotent.PaperI.Geometry
