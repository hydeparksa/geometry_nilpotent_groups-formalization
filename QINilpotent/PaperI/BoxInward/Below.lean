module

public import QINilpotent.PaperI.BoxInward.Raw

/-! Beyond the record index the original interpolant with a minus sign gives the required approximation at every finer scale. -/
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

theorem Record.below (hp : 0 < ρ) (hs : σ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (x : G) {j : ℕ}, (z n).m ≤ j →
      BallFit H.horizontal (z n).u x (ρ * (1/64)^j) (B * (1/16)^j) := by
  obtain ⟨K,hK,raw⟩ := M.box_norm f U
  refine ⟨K*ρ,by positivity,?_⟩
  filter_upwards [Record.inv_bound z] with n hn x j hj
  let w := z n
  have ht : 1 ≤ w.t := w.range.aspect
  have h : w.t ≤ aspectAt j := aspect_mono hj
  have hi : w.ε⁻¹ ≤ aspectAt j := hn.trans
    ((Real.rpow_le_rpow_of_exponent_le ht hs).trans ((Real.rpow_one _).le.trans h))
  have ht' := w.tpos
  have he := w.epos
  have ha := aspect_pos j
  refine ⟨-(w.ε⁻¹ • w.A),?_⟩
  intro y hy
  change ‖w.u (x*y) - w.u x - _‖ ≤ _
  rw [w.increment,LinearMap.neg_apply,LinearMap.smul_apply,smul_sub,sub_neg_eq_add,
    sub_add_cancel,norm_smul,Real.norm_of_nonneg (by positivity)]
  have l := raw w.ω (w.shift x) (t := w.t) w.range.rpos ht y
  refine (mul_le_mul hi (l.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left h hK) hy dist_nonneg (by positivity))) (norm_nonneg _) ha.le).trans_eq ?_
  rw [show aspectAt j * (K * aspectAt j * (ρ * (1/64)^j)) =
    K*ρ*(aspectAt j * aspectAt j * (1/64)^j) by ring,aspectAt,← mul_pow,← mul_pow]
  norm_num

end QINilpotent.PaperI.Geometry
