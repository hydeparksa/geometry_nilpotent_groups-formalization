module

public import QINilpotent.PaperI.ThresholdEnvelope.Pieces
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The threshold is equivalent to geometric summability, for any ratio greater than one. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology


namespace Threshold
variable {w : ℝ → ℝ} {a b C : ℝ}
variable {l : ℝ} (hw : Envelope w) (hl : 1 < l)

include hl

theorem cover : (⋃ n : ℕ, Ico (l^n) (l^(n+1))) = Ici 1 := by
  have nbd : ¬BddAbove (range (fun n : ℕ => l^n)) := by
    rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hl).eventually (eventually_gt_atTop b)).exists
    exact (not_le_of_gt hn) (hb (mem_range_self n))
  have eq := iUnion_Ico_map_succ_eq_Ici (f := fun n : ℕ => l^n)
    (fun n => show l^0 ≤ l^n from pow_le_pow_right₀ hl.le (Nat.zero_le _)) nbd
  simpa only [Nat.bot_eq_zero,pow_zero,Order.succ_eq_add_one] using eq

include hw

theorem geometric_criterion :
    IntegrableGrowth w ↔ Summable (fun n : ℕ => term w w (l^n)) := by
  let A := fun n : ℕ => Ico (l^n) (l^(n+1))
  have piece (n : ℕ) :
      (l-1)/l * term w w (l^(n+1)) ≤ (∫ x in A n, density w x) ∧
      (∫ x in A n, density w x) ≤ (l-1) * term w w (l^n) := by
    unfold A
    rw [pow_succ']
    exact geometric_piece hw hl (one_le_pow₀ hl.le)
  unfold IntegrableGrowth
  rw [← cover hl]
  change IntegrableOn (density w) (⋃ n, A n) volume ↔ _
  constructor
  · intro h
    have mono : Monotone (fun n : ℕ => l^n) := fun _ _ h => pow_le_pow_right₀ hl.le h
    have s := (hasSum_integral_iUnion (fun _ => measurableSet_Ico)
      mono.pairwise_disjoint_on_Ico_succ h).summable
    have p : 0 < (l-1)/l := div_pos (sub_pos.mpr hl) (zero_lt_one.trans hl)
    apply (summable_nat_add_iff 1).mp
    apply (summable_mul_left_iff p.ne').mp
    exact .of_nonneg_of_le (fun _ =>
      mul_nonneg p.le (term_pos hw hw (one_le_pow₀ hl.le)).le) (fun n => (piece n).1) s
  intro h
  apply integrableOn_iUnion_of_summable_integral_norm
    (fun n => hw.local_int (one_le_pow₀ hl.le))
  simp only [Real.norm_eq_abs,abs_of_nonneg (density_nonneg w _)]
  exact .of_nonneg_of_le (fun _ => integral_nonneg (density_nonneg w))
    (fun n => (piece n).2) (h.mul_left (l-1))

omit hl in
theorem dyadic_criterion : IntegrableGrowth w ↔ Summable (dyad w w) :=
  geometric_criterion hw (show (1:ℝ) < 2 by norm_num)

end Threshold

end QINilpotent.PaperI
