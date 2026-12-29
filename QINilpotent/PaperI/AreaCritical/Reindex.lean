module

public import QINilpotent.PaperI.AreaWindow.Alternatives
public import QINilpotent.PaperI.ListSquare.Convolution

/-! Doubled windows at arbitrary real multiples of the dyadic scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak
open Estimates Transfer Areas Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {Y Z : L} {a s : ℝ} {x : Hilbert μ} {f : G → Hilbert μ}
    {p d : ℕ → Hilbert μ}


theorem Squares.rescale {b c : ℕ → ℝ} {k : ℕ → ℕ} (hk : Function.Injective k)
    (h : Squares (fun n => b n • p n))
    (hb : ∀ n, |c n| ≤ 2 * |b (k n)|) :
    Squares (fun n => c n • p (k n)) := by
  have hh : Squares (fun n => b (k n) • p (k n)) := h.raw.reindex hk
  apply (hh.abs.smul 2).dominated
  intro n
  rw [abs_smul_eq,abs_smul_eq,smul_smul]
  exact smul_le_smul_of_nonneg_right (hb n) (abs_nonneg _)

theorem dyadic_index (hs : 1 ≤ s) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ n : ℕ, 2^(k n) ≤ (2^n:ℝ)^s ∧ (2^n:ℝ)^s ≤ 2 * 2^(k n) := by
  let k (n : ℕ) := ⌊(n:ℝ)*s⌋₊
  have h₀ (n : ℕ) : (k n:ℝ) ≤ (n:ℝ)*s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have h₁ (n : ℕ) : (n:ℝ)*s < (k n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,strictMono_nat_of_lt_succ (fun n => ?_),fun n => ?_⟩
  · have hh : (k n:ℝ) < k (n+1) := by
      have hv := h₁ (n+1)
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hv
      linarith [h₀ n]
    exact_mod_cast hh
  rw [← Real.rpow_natCast_mul (by norm_num)]
  constructor
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h₀ _)
  rw [mul_comm (2:ℝ),← pow_succ,← Real.rpow_natCast,Nat.cast_succ]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h₁ _).le

theorem ReturnWindow.multiple (hs : 1 ≤ s) (h : ReturnWindow e S Z 2 1 x p d) :
    ∃ p' d' : ℕ → Hilbert μ, ReturnWindow e S Z (2*s) s x p' d' := by
  obtain ⟨k,hk,hb⟩ := dyadic_index hs
  refine ⟨fun n => p (k n),fun n => d (k n),h.velocity,fun n => h.derivative _,?_,?_⟩
  · refine Squares.rescale hk.injective h.primitive fun n => ?_
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity),Real.rpow_one]
    exact (inv_anti₀ (by positivity) (hb n).1).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine Squares.rescale hk.injective h.residual fun n => ?_
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity),show 2*s-s = s by ring,
    show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
  exact (hb n).2

end QINilpotent.PaperI.Areas
