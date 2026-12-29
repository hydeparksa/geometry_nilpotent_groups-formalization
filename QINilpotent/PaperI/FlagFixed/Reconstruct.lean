module

public import QINilpotent.PaperI.FlagFixed.Predecessor

/-! Summing the jumps of the levels containing a vector recovers its height. Induct on the finite range, removing the last cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Flag
open Module Set
open Filter Topology Metric MeasureTheory Measure PaperII.Degree
open scoped ContDiff

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Height
variable (b : Height V) (s : Finset (Submodule ℝ V))
open scoped Classical

noncomputable def total (x : V) := ∑ S ∈ s, b.piece S x

theorem reconstruct (nonneg : ∀ x, 0 ≤ b.val x)
    (all : ∀ S, 0 < b.jump S → S ∈ s) (x : V) : b.total s x = b.val x := by
  suffices ∀ r ∈ Set.range b.val, ∀ z, b.val z = r → b.total s z = r from
    this _ (mem_range_self x) x rfl
  intro r hr
  apply (b.finite.wellFoundedOn (r := (· < ·))).induction hr
  rintro _ _ ih z rfl
  by_cases p : 0 < b.val z
  · have m : b.cut z ∈ s :=
      all _ ((b.jump_cut p).symm ▸ sub_pos.mpr (b.outer_cut p))
    have step : b.total (s.erase (b.cut z)) z = b.outer (b.cut z) := by
      rcases b.outer_eq (b.cut z) with zero | ⟨y,hy,e⟩
      · rw [zero,total]
        apply Finset.sum_eq_zero
        intro S h
        by_cases q : 0 < b.jump S
        · by_cases w : z ∈ S
          · have u := b.crosses S (Finset.mem_erase.mp h).1 q w
            exact False.elim ((b.jump_pos S |>.mp q).not_ge
              (u.trans (zero.le.trans (b.outer_nonneg S))))
          · exact ite_eq_right w
        · simp [piece,le_antisymm (le_of_not_gt q) (b.jump_mem S).1]
      · have d : b.val y < b.val z := e.trans_lt (b.outer_cut p)
        rw [← e,← ih _ (mem_range_self y) d y rfl]
        unfold total
        rw [← Finset.sum_erase_add _ (fun S => b.piece S y) m]
        have n : b.piece (b.cut z) y = 0 := ite_eq_right hy
        rw [n,add_zero]
        apply Finset.sum_congr rfl
        intro S h
        by_cases q : 0 < b.jump S
        · by_cases w : z ∈ S
          · have u := b.crosses S (Finset.mem_erase.mp h).1 q w
            have v : y ∈ S := by
              rw [← b.jump_level S q]
              exact u.trans e.ge
            simp [piece,w,v]
          · have v : y ∉ S := fun hy' => w (b.up S q hy' d.le)
            simp [piece,w,v]
        · simp [piece,le_antisymm (le_of_not_gt q) (b.jump_mem S).1]
    have w : b.piece (b.cut z) z = b.jump (b.cut z) := ite_eq_left (b.mem_cut.mpr le_rfl)
    rw [total,← Finset.sum_erase_add _ _ m,w,b.jump_cut p]
    change b.total _ z + _ = _
    rw [step,add_sub_cancel]
  · have u := le_of_not_gt p
    rw [total,Finset.sum_eq_zero (fun S _ => b.piece_zero S u)]
    exact le_antisymm (nonneg z) u

end Height

end QINilpotent.PaperI.Flag
