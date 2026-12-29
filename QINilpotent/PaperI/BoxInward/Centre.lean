module

public import QINilpotent.PaperI.BoxInward.Window

/-! The extra cost of any bounded change of normalised centre fits in the doubled allowance. -/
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

theorem Record.shift_bound (R : ℝ) :
    ∀ᶠ n in atTop, ∀ {x : G}, dist 1 x ≤ R → dist 1 ((z n).shift x) * (z n).t ≤ 2*(z n).R^4 := by
  obtain ⟨B,hB,lip⟩ := boxAction_lipschitz f U
  filter_upwards [(Record.height_large z).eventually (eventually_ge_atTop (B*R))] with n hn x hx
  let w := z n
  have hp := w.range.rpos
  have ht := w.tpos
  have hh := w.range.height
  have hh' := w.range.hpos
  have hs : B * dist 1 x ≤ w.R^2 := (mul_le_mul_of_nonneg_left hx hB.le).trans
    (hn.trans (by change w.R ≤ w.R^2; nlinarith))
  have hg : w.r * w.t^2 ≤ w.R^2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ w.range.aspect (by decide : 2 ≤ 4)) hp.le).trans w.range.upper
  have h := lip (t := w.t) hp w.range.aspect 1 x
  rw [map_one] at h
  have b := dist_mul_left w.b 1 (boxAction f U w.r w.t x)
  rw [mul_one] at b
  have k := (dist_triangle 1 w.b (w.shift x)).trans (add_le_add le_rfl (b.le.trans h))
  refine (mul_le_mul_of_nonneg_right k ht.le).trans ?_
  rw [add_mul,two_mul]
  refine add_le_add w.range.base ?_
  rw [show B*(w.r*w.t)*dist 1 x*w.t = B*dist 1 x*(w.r*w.t^2) by ring]
  exact (mul_le_mul hs hg (by positivity) (by positivity)).trans_eq (by change _ = w.R^4; ring)

end QINilpotent.PaperI.Geometry
