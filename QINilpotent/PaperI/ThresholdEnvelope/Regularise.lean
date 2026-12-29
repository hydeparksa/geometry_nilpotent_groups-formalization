module

public import QINilpotent.PaperI.ThresholdEnvelope.Basic

/-! For a monotone positive bound the largest admissible minorant is obtained by taking the running infimum of the ratio. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
variable {w : ℝ → ℝ} {a b C : ℝ}

structure Increasing (w : ℝ → ℝ) : Prop where
  pos : ∀ ⦃r⦄, 1 ≤ r → 0 < w r
  mono : MonotoneOn w (Ici 1)

noncomputable def minorant (w : ℝ → ℝ) (r : ℝ) :=
  r * sInf ((fun t => w t / t) '' Icc 1 r)

namespace Increasing
variable (h : Increasing w) {s r : ℝ}
include h

theorem lower (_hr : 1 ≤ r) {x : ℝ} (hx : x ∈ (fun t => w t / t) '' Icc 1 r) :
    w 1 / r ≤ x := by
  obtain ⟨t,⟨ht,tr⟩,rfl⟩ := hx
  exact div_le_div₀ (h.pos ht).le (h.mono le_rfl ht ht) (zero_lt_one.trans_le ht) tr

theorem ratio_le (ht : 1 ≤ s) (tr : s ≤ r) :
    minorant w r / r ≤ w s / s := by
  have hr := ht.trans tr
  rw [minorant,mul_div_cancel_left₀ _ (zero_lt_one.trans_le hr).ne']
  exact csInf_le ⟨_,fun _ hx => h.lower hr hx⟩ ⟨s,⟨ht,tr⟩,rfl⟩

theorem minorant_le (hr : 1 ≤ r) : minorant w r ≤ w r :=
  (div_le_div_iff_of_pos_right (zero_lt_one.trans_le hr)).mp (h.ratio_le hr le_rfl)

omit h in
theorem le_minorant (hr : 1 ≤ r) {z : ℝ}
    (h : ∀ t ∈ Icc 1 r, z / r ≤ w t / t) : z ≤ minorant w r := by
  rw [minorant,← div_le_iff₀' (zero_lt_one.trans_le hr)]
  refine le_csInf ⟨_,1,⟨le_rfl,hr⟩,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  exact h _ ht

theorem regular : Envelope (minorant w) where
  pos := by
    intro r hr
    refine (h.pos le_rfl).trans_le (le_minorant hr fun t ht => ?_)
    exact h.lower hr ⟨t,ht,rfl⟩
  mono := by
    intro s hs r hr sr
    apply le_minorant hr
    rintro t ⟨ht,tr⟩
    rcases le_total t s with ts|st
    · have hp := zero_lt_one.trans_le hs
      exact (div_le_div_of_nonneg_left (show 0 ≤ minorant w s by
        exact (h.pos le_rfl).le.trans (le_minorant hs fun t ht => h.lower hs ⟨t,ht,rfl⟩))
          hp sr).trans (h.ratio_le ht ts)
    exact div_le_div₀ (h.pos ht).le ((h.minorant_le hs).trans (h.mono hs ht st))
      (zero_lt_one.trans_le ht) tr
  ratio := by
    intro s hs r hr sr
    change minorant w r / r ≤ minorant w s / s
    conv_rhs => rw [minorant,mul_div_cancel_left₀ _ (zero_lt_one.trans_le hs).ne']
    refine le_csInf ⟨_,1,⟨le_rfl,hs⟩,rfl⟩ ?_
    rintro _ ⟨t,⟨ht,ts⟩,rfl⟩
    exact h.ratio_le ht (ts.trans sr)

end Increasing

end Threshold

end QINilpotent.PaperI
