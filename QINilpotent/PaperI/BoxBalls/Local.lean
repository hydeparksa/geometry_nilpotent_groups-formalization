module

public import QINilpotent.PaperI.BoxBalls.Growth

/-! Every fixed ball eventually lies within the range of the uniform subquadratic estimate. -/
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
variable {a h ρ E : ℝ}
variable [Fintype ι]
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)

theorem Box.local_bound (q : Box f U Q) (b : BoxInterior f U Q ρ)
    (hp : 0 < ρ) (hs : σ ≤ 1) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ {y : G}, dist 1 y ≤ R → ‖(z n).u y‖ ≤ B := by
  obtain ⟨K,hK,est⟩ := q.growth (M := M) b hs κ C
  have large : Tendsto (fun j : ℕ => ρ * 8^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 8)).const_mul_atTop hp
  obtain ⟨j,hj⟩ := (large.eventually (eventually_ge_atTop R)).exists
  refine ⟨K*32^j,by positivity,?_⟩
  filter_upwards [(Record.index_large z).eventually (eventually_ge_atTop j)] with n hn y hy
  exact est (z n) hn (hy.trans hj)

end QINilpotent.PaperI.Geometry
