module

public import QINilpotent.PaperII.Neutral.Nonpositive

/-! Bounding weights on the exterior algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

structure Positive (A : L →L[ℝ] L) (p : Fin s → L) (w : Fin s → ℝ) : Prop where
  pos : ∀ j, 0 < w j
  eigen : ∀ j, p j ∈ eig A (w j)

omit [FiniteDimensional ℝ L] in
theorem Positive.tail {p : Fin (s+1) → L} {w : Fin (s+1) → ℝ} (h : Positive A p w) :
    Positive A (Fin.tail p) (Fin.tail w) :=
  ⟨fun j => h.pos j.succ,fun j => h.eigen j.succ⟩

omit [FiniteDimensional ℝ L] in
theorem Positive.sum_pos (h : Positive A p w) (hs : 0 < s) : 0 < ∑ j, w j := by
  let : NeZero s := ⟨hs.ne'⟩
  exact Finset.sum_pos (fun j _ => h.pos j) Finset.univ_nonempty

theorem Positive.cap (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (ht : ∑ j, w j < t) (n : ℕ) : part (frame p ⊔ W) n ≤ levels A n (Iio t) := by
  induction s generalizing n t with
  | zero =>
    rw [Finset.sum_of_isEmpty] at ht
    rw [frame_nil,bot_sup_eq]
    exact (hw.decompose hn n).trans (sup_le ((part_neutral hn).trans (in_band ht))
      (low_mono ht.le _ _))
  | succ s ih =>
    cases n with
    | zero =>
      exact le_top.trans ((empty_fixed A).trans (in_band (lt_trans (h.sum_pos (by omega)) ht)))
    | succ n =>
      rw [frame_step,sup_assoc,part_line]
      rw [Fin.sum_univ_succ] at ht
      refine sup_le ?_ (ih h.tail (lt_trans (lt_add_of_pos_left _ (h.pos 0)) ht) _)
      rintro _ ⟨C,hC,rfl⟩
      have low := ih h.tail (t := t-w 0) (lt_sub_iff_add_lt'.mpr ht) n hC
      simpa only [add_sub_cancel] using low_insert (h.eigen 0) low

theorem Positive.short (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (hs : n < s) : part (frame p ⊔ W) n ≤ levels A n (Iio (∑ j, w j)) := by
  induction s generalizing n with
  | zero => omega
  | succ s ih =>
    cases n with
    | zero => exact le_top.trans ((empty_fixed A).trans (in_band (h.sum_pos hs)))
    | succ n =>
      rw [frame_step,sup_assoc,part_line,Fin.sum_univ_succ]
      refine sup_le ?_ (h.tail.cap hw hn (lt_add_of_pos_left _ (h.pos 0)) _)
      rintro _ ⟨C,hC,rfl⟩
      exact low_insert (h.eigen 0) (ih h.tail (Nat.lt_of_succ_lt_succ hs) hC)

theorem Positive.decompose (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (n : ℕ) : part (frame p ⊔ W) (n+s) ≤
      (part N n).map (pile n p) ⊔ levels A (n+s) (Iio (∑ j, w j)) := by
  induction s with
  | zero =>
    rw [frame_nil,bot_sup_eq,Finset.sum_of_isEmpty]
    exact (hw.decompose hn n).trans (sup_le_sup (fun C hC => ⟨C,hC,rfl⟩) le_rfl)
  | succ s ih =>
    change part _ (n+s+1) ≤ _
    rw [frame_step,sup_assoc,part_line,Fin.sum_univ_succ]
    refine sup_le ?_ ((h.tail.cap hw hn (lt_add_of_pos_left _ (h.pos 0)) _).trans le_sup_right)
    rintro _ ⟨C,hC,rfl⟩
    obtain ⟨B,hB,D,hD,rfl⟩ := Submodule.mem_sup.mp (ih h.tail hC)
    obtain ⟨E,hE,rfl⟩ := Submodule.mem_map.mp hB
    rw [map_add]
    exact Submodule.add_mem_sup ⟨_,hE,rfl⟩ (low_insert (h.eigen 0) hD)

end QINilpotent.PaperII.Neutral
