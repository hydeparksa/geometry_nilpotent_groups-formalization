module

public import QINilpotent.PaperI.BoxRecords.Prior

/-! At the crossing itself the same argument works with twice the allowance for the centre. -/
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
variable {f M U Q} [Fintype ι] (q : Box f U Q)

include q in
theorem Box.top_estimate (κ σ C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (z : Record f M U Q κ σ C n) {b : G},
      dist 1 b * z.t ≤ 2*z.R^4 → ∀ w ∈ Q, ‖M.error f U z.ω b z.r z.t w‖ ≤ B * z.ε := by
  obtain ⟨L,hL,h⟩ := q.doubling M
  refine ⟨L * (2:ℝ)^σ,by positivity,?_⟩
  intro n z b hb w hw
  have hh : BoxRange κ z.R (z.t/2) (z.r*2) (dist 1 b) :=
    { z.range.half z.two dist_nonneg with base := by linarith }
  have he := z.epos
  have est := h z.range.rpos z.tpos (show 0 ≤ z.ε * (2:ℝ)^σ by positivity) (z.half_bound hh) w hw
  exact est.trans_eq (by ring)

include q in
theorem Box.divided_bound (κ σ C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (z : Record f M U Q κ σ C n), ∀ w ∈ Q, ‖z.u w‖ ≤ B := by
  obtain ⟨L,hL,h⟩ := q.top_estimate (M := M) κ σ C
  refine ⟨L,hL,?_⟩
  intro n z w hw
  have hh : dist 1 z.b * z.t ≤ 2*z.R^4 := z.range.base.trans (by nlinarith [sq_nonneg (z.R^2)])
  rw [← mul_le_mul_iff_right₀ z.epos,← Real.norm_of_nonneg z.epos.le,
    ← norm_smul,z.error,Real.norm_of_nonneg z.epos.le,mul_comm z.ε]
  exact h z hh w hw

end QINilpotent.PaperI.Geometry
