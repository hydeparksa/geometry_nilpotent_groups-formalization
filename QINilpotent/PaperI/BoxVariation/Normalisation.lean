module

public import QINilpotent.PaperI.BoxVariation.Clean

/-! The limit retains all the normalisations imposed by interpolation. -/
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
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n} {l : Ultrafilter ℕ} {u : G → V}
namespace Record.Limits
variable (h : Record.Limits z l u)
include h

omit [FiniteDimensional ℝ V] in
theorem one : u 1 = 0 := tendsto_nhds_unique_of_eventuallyEq (h 1) tendsto_const_nhds
  (Eventually.of_forall fun n => (z n).u_one)

theorem projected (y : G) : clean f (u y) = u y :=
  tendsto_nhds_unique_of_eventuallyEq
    (((clean f).continuous_of_finiteDimensional.tendsto _).comp (h y)) (h y)
    (Eventually.of_forall fun n => (z n).clean_u y)

theorem matching (j : ι) : piece f (f.w j) (u (H.horizontal.lift (f.e j))) = 0 :=
  tendsto_nhds_unique_of_eventuallyEq
    (((piece f (f.w j)).continuous_of_finiteDimensional.tendsto _).comp (h _)) tendsto_const_nhds
    (Eventually.of_forall fun n => (z n).matching j)

end Record.Limits

end QINilpotent.PaperI.Geometry
