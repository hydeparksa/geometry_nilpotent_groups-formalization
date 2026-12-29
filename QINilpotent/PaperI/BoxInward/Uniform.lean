module

public import QINilpotent.PaperI.BoxInward.Positive

/-! A common error bound includes the initial scale at each shifted centre. -/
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

theorem Box.inward (q : Box f U Q) (b : BoxInterior f U Q ρ)
    (hs : σ ≤ 1) (hk : κ ≤ 1/5) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (z : Record f M U Q κ σ C n) {x : G},
      dist 1 (z.shift x) * z.t ≤ 2*z.R^4 → ∀ {j : ℕ}, j ≤ z.m →
      BallFit H.horizontal z.u x (ρ * (1/64)^j) (B * (1/16)^j) := by
  obtain ⟨K,hK,top⟩ := q.top_estimate (M := M) κ σ C
  have hp := pieceBound_nonneg f
  refine ⟨pieceBound f + pieceBound f * K + 1,by positivity,?_⟩
  intro n z x hx j hm
  rcases Nat.eq_zero_or_pos j with e|hj
  · subst j
    have bd : ∀ w ∈ Q, ‖M.error f U z.ω (z.shift x) (z.r*1) (z.t*1) w‖ ≤ z.ε * K := by
      simpa only [mul_one,mul_comm z.ε K] using top z hx
    refine (z.approximation b x zero_lt_one zero_lt_one le_rfl bd).mono ?_ ?_
    · simp
    · rw [pow_zero,mul_one,mul_one]
      linarith
  · exact (z.inward b hs hk hx hj hm).mono le_rfl
      (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

end QINilpotent.PaperI.Geometry
