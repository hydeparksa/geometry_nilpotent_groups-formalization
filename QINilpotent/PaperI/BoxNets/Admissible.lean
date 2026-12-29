module

public import QINilpotent.PaperI.BoxReadings.Theorem

/-! The base and all fixed words at first crossings satisfy the bounds in the ordinary tests eventually. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

namespace Record
variable (z : ∀ n : ℕ, Record f M U Q κ σ C n)

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] in
theorem sized (w : List V) : ∀ᶠ n in atTop, Sized n w := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => ⟨Nat.zero_le _,by simp⟩
  | cons v w ih =>
    filter_upwards [ih,eventually_ge_atTop (v::w).length,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖v‖)] with n hn len hv
    refine ⟨len,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hv
    exact hn.2 _ h

theorem fits [Fintype ι] {k : ℝ → ℕ} (hk : Tendsto k atTop atTop) (w : List V) :
    ∀ᶠ n in atTop, Fits (k (z n).R) ((z n).r^(1+κ)) ((z n).letters w) := by
  obtain ⟨N,hN,b⟩ := stretch_count f (z 0).range.pos hk
  filter_upwards [(height_large z).eventually b,
    (hN.comp (height_large z)).eventually (sized w)] with n hn hw
  exact hn (z n).r (z n).range.lo (z n).t (z n).range.aspect (z n).range.aspect_le w hw

omit [FiniteDimensional ℝ V] in
theorem ordinary_range (z : Record f M U Q κ σ C n) : M.range z.R z.ω z.b z.r :=
  ⟨z.good,z.range.lo,z.range.hi,z.range.centre dist_nonneg⟩

omit [FiniteDimensional ℝ V] in
theorem point (z : Record f M U Q κ σ C n) (w : List V) :
    wordPoint H (z.letters w) = U.act (stretch f z.r z.t) (wordPoint H w) :=
  map_word U _ _

end Record

end QINilpotent.PaperI.Geometry
