module

public import QINilpotent.PaperI.CycleParts.Summable

/-! Summable adjacent differences justify interchanging the smoothing and cut limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace



theorem difference_sum {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u atTop (𝓝 a))
    (hs : Summable (fun n => u (n+1) - u n)) :
    ∑' n, (u (n+1) - u n) = a - u 0 := by
  apply HasSum.tsum_eq
  rw [hs.hasSum_iff_tendsto_nat]
  simp only [Finset.sum_range_sub]
  exact h.sub_const _

theorem exchange (F : ℕ → ℕ → ℝ) (g v : ℕ → ℝ)
    (row : ∀ j, Tendsto (F j) atTop (𝓝 (v j)))
    (col : ∀ n, Tendsto (fun j => F j n) atTop (𝓝 (g n)))
    (diag : Tendsto g atTop (𝓝 0)) {m : ℕ → ℝ}
    (hs : Summable m) (bound : ∀ j n, |F j (n+1) - F j n| ≤ m n) :
    Tendsto v atTop (𝓝 0) := by
  let f (j n : ℕ) := F j (n+1) - F j n
  let w (n : ℕ) := g (n+1) - g n
  have he (n : ℕ) : Tendsto (fun j => f j n) atTop (𝓝 (w n)) := (col _).sub (col _)
  have hb (j n : ℕ) : ‖f j n‖ ≤ m n := by rw [Real.norm_eq_abs]; exact bound j n
  have hl := tendsto_tsum_of_dominated_convergence hs he (Eventually.of_forall hb)
  have hw : Summable w := Summable.of_norm_bounded hs
    (fun n => le_of_tendsto (he n).norm (Eventually.of_forall fun j => hb j n))
  have hf (j : ℕ) : ∑' n, f j n = v j - F j 0 :=
    difference_sum (row j) (Summable.of_norm_bounded hs (hb j))
  rw [show ∑' n, w n = 0 - g 0 from difference_sum diag hw] at hl
  have hh := hl.add (col 0)
  simpa only [hf,sub_add_cancel] using hh

end QINilpotent.PaperI.Mark
