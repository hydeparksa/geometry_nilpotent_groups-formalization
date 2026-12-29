module

public import QINilpotent.PaperI.EstimateHeat.Tail
public import QINilpotent.PaperI.EstimateHeat.Series

/-! Pairing the heat identity with a tempered distribution. The only
infinite sums are scalar, after all differentiations have been taken. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

theorem push_congr {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {A : GradedScale e}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : r = s) :
    A.push hr = A.push hs := by subst s; rfl

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {u : 𝓢(L, ℝ) →L[ℝ] ℝ} {Z : ℕ → 𝓢(L, ℝ) →L[ℝ] ℝ}
    {n : ℕ} {f g h : 𝓢(L, ℝ)}

def HeatStep (C : CentralFiltration e c) (A : GradedScale e)
    (ν : Measure L) [IsAddHaarMeasure ν] {q : ℝ} (hq : 1 < q) (d : ℕ)
    (u v : 𝓢(L, ℝ) →L[ℝ] ℝ) (f g h : 𝓢(L, ℝ)) : Prop :=
  ∀ r (hr : 0 < r), u (convS C ν f (A.push hr h)) -
    u (convS C ν f (A.push (mul_pos hr (zero_lt_one.trans hq)) h)) =
    r^d * v (convS C ν f (A.push hr g))

variable {a k : ℝ} {B : ℕ → ℝ} (step : HeatStep C A ν hq d u (Z n) f g h)

include step in
theorem initial (D : Dilations G) (hk : 0 < k)
    (ctl : ∀ t, |Z n (sweep C A ν false t g f)| ≤ k * B n) (j : ℕ) :
    |u (convS C ν f (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) (j+1))) h)) -
     u (convS C ν f (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) j)) h))| ≤
      k * (((q^d)⁻¹)^j * |B n|) := by
  have hp := zero_lt_one.trans hq
  have hs := inv_pos.mpr (pow_pos hp (j+1))
  have eq : (q^(j+1))⁻¹ * q = (q^j)⁻¹ := by rw [pow_succ,mul_inv,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  rw [← push_congr (mul_pos hs hp) (inv_pos.mpr (pow_pos hp j)) eq,step _ hs,
    conv_small C A ν D hs (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)),abs_mul,
    abs_of_pos (pow_pos hs _),mul_left_comm k]
  have lt : ((q^(j+1))⁻¹)^d ≤ ((q^d)⁻¹)^j := by
    rw [inv_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm d j]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ hq.le (Nat.mul_le_mul_right _ (Nat.le_succ j)))
  exact mul_le_mul lt ((ctl _).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le))
    (abs_nonneg _) (by positivity)

include step in
theorem terminal (hk : 0 < k) (ha : 0 ≤ a)
    (scale : ∀ j : ℕ, ∀ ψ, Z n (A.push (pow_pos (zero_lt_one.trans hq) j) ψ) =
      a^j * Z (n+j) ψ)
    (ctl : ∀ j t, |Z j (sweep C A ν true t f g)| ≤ k * B j) (j : ℕ) :
    |u (convS C ν f (A.push (pow_pos (zero_lt_one.trans hq) j) h)) -
     u (convS C ν f (A.push (pow_pos (zero_lt_one.trans hq) (j+1)) h))| ≤
      k * ((q^d * a)^j * |B (n+j)|) := by
  have hp := zero_lt_one.trans hq
  have hs := pow_pos hp j
  rw [push_congr (pow_pos hp (j+1)) (mul_pos hs hp) (pow_succ q j),step _ hs,
    conv_large C A ν hs (one_le_pow₀ hq.le),scale,abs_mul,abs_mul,
    abs_of_pos (pow_pos hs _),abs_of_nonneg (pow_nonneg ha j)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((ctl (n+j) _).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le)) (pow_nonneg ha j)) (pow_pos hs d).le).trans
  rw [← pow_mul q j d,Nat.mul_comm j d,pow_mul,mul_pow]
  exact le_of_eq (by ring)

end Heat

end QINilpotent.PaperI.Estimates
