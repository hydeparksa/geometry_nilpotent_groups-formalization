module

public import QINilpotent.PaperI.BoxVariation.Pointwise

/-! The Hölder estimate supplies continuity and convergence at moving inputs. -/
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

omit hl q hs hk h [IsIsometricSMul G G] [IsTopologicalGroup G] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] in
theorem moving_holder {I : Type*} {p : Filter I} {x : I → G} {y : G}
    {g : I → G → V} {v : V} {B : ℝ} (lim : Tendsto (fun n => g n y) p (𝓝 v))
    (hx : Tendsto x p (𝓝 y))
    (bd : ∀ᶠ n in p, ∀ {w}, dist 1 w ≤ dist 1 y + 1 →
      dist (g n y) (g n w) ≤ B * (dist y w)^(2/3:ℝ)) :
    Tendsto (fun n => g n (x n)) p (𝓝 v) := by
  apply lim.congr_dist
  have t := (((tendsto_const_nhds (x := y)).dist hx).rpow_const
    (Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).const_mul B
  rw [dist_self,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t
  filter_upwards [bd,((tendsto_const_nhds (x := 1)).dist hx).eventually
    (gt_mem_nhds (lt_add_one _))] with n hn hw
  exact hn (le_of_lt hw)

theorem Record.Limits.moving {x : ℕ → G} {y : G} (hx : Tendsto x (l : Filter ℕ) (𝓝 y)) :
    Tendsto (fun n => (z n).u (x n)) (l : Filter ℕ) (𝓝 (u y)) := by
  obtain ⟨B,_,est⟩ := q.holder z hs hk (dist 1 y + 1)
  refine moving_holder (g := fun n => (z n).u) (B := B) (h y) hx ?_
  filter_upwards [est.filter_mono hl] with n hn w hw
  exact hn (lt_add_one _).le hw

theorem Record.Limits.continuous : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨B,_,est⟩ := q.holder z hs hk (dist 1 y + 1)
  refine moving_holder (g := fun _ => u) (B := B) tendsto_const_nhds
    (tendsto_id : Tendsto (fun w : G => w) (𝓝 y) (𝓝 y)) ?_
  refine Eventually.of_forall fun _ {_} hw => le_of_tendsto ((h y).dist (h _)) ?_
  filter_upwards [est.filter_mono hl] with n hn
  exact hn (lt_add_one _).le hw

end QINilpotent.PaperI.Geometry
