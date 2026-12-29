module

public import QINilpotent.PaperI.NetLift.Scale

/-! Balances the two errors in the curve comparison with a prescribed inverse power. -/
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

theorem partition_mesh {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∃ n : ℕ, 2 ≤ n ∧ B * ((n:ℝ) * (2 * (R^((k+1)+(k+1)))⁻¹) +
      (n:ℝ)⁻¹) ≤ (R^k)⁻¹ := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (5*B)] with R hR hb
  have hp : 0 < R := by linarith
  let t := R^(k+1)
  have ht : 2 ≤ t := hR.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k))
  have ht' : 0 < t := by linarith
  have hn := Nat.le_ceil t
  have hn' : 2 ≤ ⌈t⌉₊ := by exact_mod_cast ht.trans hn
  have hi : (⌈t⌉₊:ℝ)⁻¹ ≤ t⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le ht' hn
  have hu : (⌈t⌉₊:ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one ht'.le]
  refine ⟨_,hn',?_⟩
  rw [pow_add R (k+1) (k+1)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ 2 * (t*t)⁻¹)) hi) hB).trans ?_
  have eq : B * (2*t * (2*(t*t)⁻¹) + t⁻¹) = 5 * B * t⁻¹ := by
    field_simp
    ring
  rw [eq]
  exact (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr ht'.le)).trans_eq (by
    dsimp only [t]
    rw [pow_succ,mul_inv,← mul_assoc,mul_comm R,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one])

end QINilpotent.PaperI.Geometry
