module

public import QINilpotent.PaperI.BoxInward.Below

/-! A single constant controls all centres in a fixed ball and all the geometric radii, including those below the cutoff. -/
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

theorem Box.scales (q : Box f U Q) (b : BoxInterior f U Q ρ)
    (hp : 0 < ρ) (hs : σ ≤ 1) (hk : κ ≤ 1/5) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ {x : G}, dist 1 x ≤ R → ∀ j : ℕ,
      ∀ {y : G}, dist 1 y ≤ ρ * (1/64)^j →
        ‖(z n).u (x*y) - (z n).u x‖ ≤ B * (1/16)^j := by
  obtain ⟨A,hA,h⟩ := q.local_bound z b hp hs (R+ρ)
  obtain ⟨K,hK,fit⟩ := q.inward (M := M) b hs hk C
  obtain ⟨T,hT,raw⟩ := Record.below z hp hs
  refine ⟨A+A+22*(K+T),by positivity,?_⟩
  filter_upwards [h,Record.shift_bound z R,raw] with n hn hi hraw x hx j y hy
  have est (l : ℕ) : BallFit H.horizontal (z n).u x (ρ*(1/64)^l) ((K+T)*(1/16)^l) := by
    rcases le_total l (z n).m with hl|hl
    · exact (fit (z n) (hi hx) hl).mono le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hT) (by positivity))
    · exact (hraw x hl).mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le)
        (by positivity))
  refine ball_steps hp (by positivity : 0 < A+A) (by positivity : 0 < K+T) ?_ est hy
  intro w hw
  have t := dist_mul_left x 1 w
  rw [mul_one] at t
  exact (norm_sub_le _ _).trans (add_le_add (hn ((dist_triangle 1 x (x*w)).trans
    (add_le_add hx (t.le.trans hw)))) (hn (hx.trans (le_add_of_nonneg_right hp.le))))

end QINilpotent.PaperI.Geometry
