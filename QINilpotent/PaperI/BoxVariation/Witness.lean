module

public import QINilpotent.PaperI.BoxVariation.Moving

/-! The moving witness remains non-zero in the limit. The outward estimate now holds at every radius in the geometric sequence. -/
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
variable {ρ : ℝ}
variable [Fintype ι]
variable {z : ∀ n : ℕ, Record f M U Q κ σ C n}
variable [IsIsometricSMul G G]
variable {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    (q : Box f U Q) (hs : σ ≤ 1) (hk : κ ≤ 1/5) {u : G → V}
variable (h : Record.Limits z l u)
include hl q hs hk h

theorem Record.Limits.witness : ∃ w ∈ Q, 1 ≤ ‖u w‖ := by
  obtain ⟨w,hw,lim⟩ := q.compact.ultrafilter_le_nhds' (l.map (fun n => (z n).w))
    (show ∀ᶠ n in (l : Filter ℕ), (z n).w ∈ Q from
      Eventually.of_forall fun n => (z n).mem)
  have conv := h.moving hl q hs hk (x := fun n => (z n).w) (y := w) lim
  exact ⟨w,hw,ge_of_tendsto conv.norm (Eventually.of_forall fun n => (z n).witness.le)⟩

omit hk in
theorem Record.Limits.growth :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 < B ∧ ∀ (j : ℕ) {y : G},
      dist 1 y ≤ ρ*8^j → ‖u y‖ ≤ B*32^j := by
  obtain ⟨ρ,hp,b⟩ := q.fits
  obtain ⟨B,hB,g⟩ := q.growth (M := M) b hs κ C
  refine ⟨ρ,B,hp,hB,?_⟩
  intro j y hy
  refine le_of_tendsto (h y).norm ?_
  filter_upwards [((Record.index_large z).eventually (eventually_ge_atTop j)).filter_mono hl]
    with n hn
  exact g (z n) hn hy

end QINilpotent.PaperI.Geometry
