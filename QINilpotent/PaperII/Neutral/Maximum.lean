module

public import QINilpotent.PaperII.Neutral.Bound

/-! In the largest weight every positive direction occurs and no negative one occurs. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology Cut Set
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {m n s : ℕ} {x y : L} {M N P : Submodule ℝ L}
    {C : Chain L n} {u : Fin n → L} {p : Fin s → L}
    {A : L →L[ℝ] L} {r t : ℝ} {w : Fin s → ℝ} {W : Submodule ℝ L}

theorem low_unique {B D : Chain L n} (hC : C ∈ level A n t) (hB : B ∈ level A n t)
    (hD : D ∈ levels A n (Iio t)) (e : B + D = C) : B = C := by
  have hd : D ∈ level A n t := by
    rw [← e] at hC
    exact (level A n t).add_mem_iff_right hB |>.mp hC
  rwa [Submodule.disjoint_def.mp (low_disjoint A n le_rfl) _ hD hd,add_zero] at e

theorem Positive.maximal (h : Positive A p w) (hn : N ≤ eig A 0) (hC : C ∈ part N n) :
    pile n p C ∈ level A (n+s) (∑ j, w j) := by
  simpa only [add_zero] using weight_pile h.eigen (part_neutral hn hC)

theorem Positive.maximum (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (nw : N ≤ W) (n : ℕ) :
    part (frame p ⊔ W) (n+s) ⊓ level A (n+s) (∑ j, w j) = (part N n).map (pile n p) := by
  apply le_antisymm
  · rintro C ⟨hC,hv⟩
    obtain ⟨B,hB,D,hD,eq⟩ := Submodule.mem_sup.mp (h.decompose hw hn n hC)
    obtain ⟨E,hE,rfl⟩ := Submodule.mem_map.mp hB
    exact ⟨E,hE,low_unique hv (h.maximal hn hE) hD eq⟩
  · rintro _ ⟨C,hC,rfl⟩
    exact ⟨pile_mem (fun j => Submodule.mem_sup_left (frame_mem p j))
      (part_mono (nw.trans le_sup_right) n hC),h.maximal hn hC⟩

theorem Positive.above (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (ht : ∑ j, w j < t) (hC : C ∈ part (frame p ⊔ W) n) (hv : C ∈ level A n t) : C = 0 :=
  Submodule.disjoint_def.mp (low_disjoint A n le_rfl) _ (h.cap hw hn ht n hC) hv

theorem Positive.before (h : Positive A p w) (hw : Below A N W) (hn : N ≤ eig A 0)
    (k : n < s) (hC : C ∈ part (frame p ⊔ W) n) (hv : C ∈ level A n (∑ j, w j)) : C = 0 :=
  Submodule.disjoint_def.mp (low_disjoint A n le_rfl) _ (h.short hw hn k hC) hv

end QINilpotent.PaperII.Neutral
