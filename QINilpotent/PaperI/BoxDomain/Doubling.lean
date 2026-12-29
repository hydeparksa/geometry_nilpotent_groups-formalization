module

public import QINilpotent.PaperI.BoxDomain.Sides

/-! Uniform doubling of the interpolated error by passing to the box at twice the radius and half the aspect ratio. -/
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
variable {r t a h : ℝ}
variable {f U} [Fintype ι] {Q : Set G} (q : Box f U Q)

include q

theorem Box.compare {ω : Ω} {b : G} (hr : 0 < r) (ht : 0 < t)
    (ha : 0 < a) (hh : 0 < h) (le : h ≤ 1) (hl : 1 ≤ a * h^(1/2 : ℝ))
    {ε : ℝ} (est : ∀ w ∈ Q, ‖M.error f U ω b (r*a) (t*h) w‖ ≤ ε) :
    ∀ w ∈ Q, ‖M.box f U ω b r t w - M.slope f U ω b (r*a) (t*h) (H.horizontal.p w)‖ ≤
      pieceBound f * a * ε := by
  intro w hw
  rw [M.compare f U _ _ hr ht ha hh]
  exact (stretch_small f ha hh le _).trans (mul_le_mul_of_nonneg_left
    (est _ (q.stable _ (stretch_contracts f ha hh le hl) w hw))
    (mul_nonneg (pieceBound_nonneg f) ha.le))

theorem Box.doubling :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω : Ω} {b : G} {r t ε : ℝ}, 0 < r → 0 < t → 0 ≤ ε →
      (∀ w ∈ Q, ‖M.error f U ω b (r*2) (t/2) w‖ ≤ ε) →
        ∀ w ∈ Q, ‖M.error f U ω b r t w‖ ≤ C * ε := by
  obtain ⟨B,hB,k⟩ := fit_bound f H.horizontal q.compact q.basis
  have p := pieceBound_nonneg f
  have bpos := zero_lt_one.trans_le hB
  refine ⟨B * (pieceBound f * 2) + 1,by positivity,?_⟩
  intro ω b r t ε hr ht he est w hw
  have hh : 1 ≤ 2 * (1/2:ℝ)^(1/2:ℝ) := by
    refine le_trans (by norm_num : (1:ℝ) ≤ 2 * (1/2:ℝ)) ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1)
  have st := q.compare M (ω := ω) (b := b) hr ht (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) hh (ε := ε)
    (by rwa [mul_one_div])
  refine (k _ _ _ (M.slope_block _ _ _ _ _ _) (by positivity) st w hw).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le he

end QINilpotent.PaperI.Geometry
