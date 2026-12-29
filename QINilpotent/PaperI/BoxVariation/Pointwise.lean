module

public import QINilpotent.PaperI.BoxInward.Holder

/-! The divided displacements have a pointwise limit along any cofinal ultrafilter. -/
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
variable [IsIsometricSMul G G]
variable {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    (q : Box f U Q) (hs : σ ≤ 1) (hk : κ ≤ 1/5) {u : G → V}

def Record.Limits (l : Ultrafilter ℕ) (u : G → V) : Prop :=
  ∀ x, Tendsto (fun n => (z n).u x) (l : Filter ℕ) (𝓝 (u x))

include hl q hs in
theorem Box.pointwise : ∃ u : G → V, Record.Limits z l u := by
  obtain ⟨ρ,hp,b⟩ := q.fits
  have point (x : G) : ∃ v, Tendsto (fun n => (z n).u x) (l : Filter ℕ) (𝓝 v) := by
    obtain ⟨K,_,h⟩ := q.local_bound z b hp hs (dist 1 x)
    have mem : ∀ᶠ n in (l : Filter ℕ), (z n).u x ∈ closedBall (0:V) K := by
      filter_upwards [h.filter_mono hl] with n hn
      rw [mem_closedBall,dist_zero_right]
      exact hn le_rfl
    obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0:V) _).ultrafilter_le_nhds'
      (l.map (fun n => (z n).u x)) mem
    exact ⟨v,hv⟩
  choose u hu using point
  exact ⟨u,hu⟩

end QINilpotent.PaperI.Geometry
