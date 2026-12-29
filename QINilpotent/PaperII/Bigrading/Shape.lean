module

public import QINilpotent.PaperII.Bigrading.Normal
public import QINilpotent.PaperII.Bigrading.Edge
public import QINilpotent.PaperII.Bigrading.Band

/-! The bracket table bounds every multiplicity by one. The predecessor
property and the swap then give the list of surviving weights, including
the possibility that the last layer has odd length. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}
    [FiniteDimensional ℝ L] {P : Multiset Parity.Degree}

open Cubic

noncomputable def generator (e : ExpChart G L) (x y : L) (a b : ℤ) : L :=
  if a = b then Z e x y (a-1).toNat else
    if b < a then X e x y b.toNat else X e y x a.toNat

omit [FiniteDimensional ℝ L] in
theorem Normal.span (h : Normal e x y a b z) : z ∈ ℝ ∙ generator e x y a b := by
  apply Submodule.mem_span_singleton.mpr
  cases h with
  | left n c =>
    exact ⟨c,by simp [generator]⟩
  | right n c =>
    exact ⟨c,by simp [generator]⟩
  | diagonal n c =>
    exact ⟨c,by simp [generator]⟩

include law

theorem Profile.banded (h : Profile e x y P) (r : Relation e x y) (s : Relation e y x) :
    Banded P := by
  constructor
  · intro a b m
    obtain ⟨z,w,n⟩ := occurs.mp (h.mem.mp m)
    change Word e x y a b z at w
    cases w.normal law r s n <;> omega
  · intro a b
    have le : part e x y (a,b) ≤ ℝ ∙ generator e x y a b := by
      apply Submodule.span_le.mpr
      intro z w
      by_cases n : z = 0
      · exact n ▸ Submodule.zero_mem _
      exact (Word.normal law r s w n).span
    rw [h.count]
    refine (Submodule.finrank_mono le).trans ?_
    simpa using finrank_span_le_card (R := ℝ) {generator e x y a b}

theorem Profile.witnesses (h : Profile e x y P) (s : ∀ i j, P.count (i,j) = P.count (j,i))
    (nz : e.ad x (e.ad x y) ≠ 0) : Witnesses P := by
  obtain ⟨m,d⟩ := h.edge law s nz
  apply parity_of_shape d h.generated
  rintro rfl a
  exact (h.banded law (h.cubic law d) ((h.reverse s).cubic law d)).shape
    h.generated h.positive s a

end QINilpotent.PaperII.Bigrading
