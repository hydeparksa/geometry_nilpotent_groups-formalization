module

public import QINilpotent.PaperI.BoxBalls.Growing

/-! Subquadratic growth up to the last available scale, by cancellation along rays. -/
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

theorem Box.growth (q : Box f U Q) (b : BoxInterior f U Q ρ) (hs : σ ≤ 1) (κ C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (z : Record f M U Q κ σ C n) {j : ℕ}, j ≤ z.m →
      ∀ {y : G}, dist 1 y ≤ ρ * 8^j → ‖z.u y‖ ≤ B * 32^j := by
  obtain ⟨B,hB,h⟩ := q.divided_bound (M := M) κ σ C
  have hp := pieceBound_nonneg f
  refine ⟨B+12*pieceBound f,by positivity,?_⟩
  intro n z j
  induction j with
  | zero =>
    intro _ y hy
    rw [pow_zero,mul_one] at hy ⊢
    exact (h z _ (b.mem hy)).trans (by linarith)
  | succ j ih =>
    intro hm y hy
    have d := z.outward b hs (Nat.succ_pos j) hm
    have hy' : dist 1 y ≤ 8 * (ρ * 8^j) := by
      rw [pow_succ] at hy
      exact hy.trans_eq (by ring)
    have small := D.scale (by norm_num : 0 < (8:ℝ)⁻¹) 1 y
    rw [map_one] at small
    have g := ih (by omega) (small.le.trans ((inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 8)).mpr hy'))
    have l := d.compare (by norm_num : (0:ℝ) < 8) hy
      (hy.trans (le_mul_of_one_le_left (dist_nonneg.trans hy) (by norm_num)))
    rw [one_mul,one_mul,z.u_one,sub_zero,sub_zero] at l
    refine l.trans ((add_le_add (mul_le_mul_of_nonneg_left g
      (by norm_num : (0:ℝ) ≤ 8)) le_rfl).trans ?_)
    rw [pow_succ]
    linarith only [show 0 ≤ B * 32^j by positivity]

end QINilpotent.PaperI.Geometry
