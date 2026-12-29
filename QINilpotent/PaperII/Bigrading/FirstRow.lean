module

public import QINilpotent.PaperII.Bigrading.Words

/-! A word with exactly one occurrence of y is an iterated adjoint of x,
up to sign. This determines all first-row multiplicities. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} (law : ContDiff ℝ ∞ e.product) {x y : L} {z : L}
    {a b : ℤ} {p q : Parity.Degree} {m n : ℕ}

noncomputable def row (e : ExpChart G L) (x y : L) : ℕ → L
  | 0 => y
  | n+1 => e.ad x (row e x y n)

theorem row_mem (e : ExpChart G L) (x y : L) (n : ℕ) :
    Word e x y n 1 (row e x y n) := by
  induction n with
  | zero => exact .right
  | succ n ih =>
    rw [row,Nat.cast_succ]
    exact .first ih

include law

theorem Word.low (w : Word e x y a b z) (nz : z ≠ 0) :
    (b = 0 → a = 1 ∧ z = x) ∧
    (b = 1 → ∃ n : ℕ, a = n ∧ (z = row e x y n ∨ z = -row e x y n)) := by
  induction w with
  | left => exact ⟨fun _ => ⟨rfl,rfl⟩,by omega⟩
  | right => exact ⟨by omega,fun _ => ⟨0,rfl,Or.inl rfl⟩⟩
  | @first a b z w ih =>
    have d := ih (fun h => nz (by rw [h,map_zero]))
    constructor
    · intro e'
      rw [(d.1 e').2,ExpChart.ad_self law] at nz
      contradiction
    · intro h
      obtain ⟨n,rfl,hn⟩ := d.2 h
      refine ⟨n+1,(Nat.cast_succ n).symm,?_⟩
      rcases hn with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (map_neg _ _)
  | @second a b z w ih =>
    have := w.positive
    refine ⟨by omega,fun h => ?_⟩
    obtain ⟨rfl,rfl⟩ := (ih (fun u => nz (by rw [u,map_zero]))).1 (by omega)
    exact ⟨1,by simp,Or.inr (ExpChart.ad_skew law _ _)⟩

theorem axis (a : ℤ) :
    part e x y (a,0) = if a = 1 then ℝ ∙ x else ⊥ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    by_cases h : z = 0
    · exact h ▸ Submodule.zero_mem _
    obtain ⟨a1,eq⟩ := (Word.low law hz h).1 rfl
    change a = 1 at a1
    rw [ite_eq_left a1,eq]
    exact Submodule.mem_span_singleton_self _
  split
  · subst a
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr Word.left.mem
  · exact bot_le

theorem first_row (n : ℕ) : part e x y (n,1) = ℝ ∙ row e x y n := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (row_mem e x y n).mem)
  intro z hz
  by_cases h : z = 0
  · exact h ▸ Submodule.zero_mem _
  obtain ⟨k,eq,hk⟩ := (Word.low law hz h).2 rfl
  change (n:ℤ) = k at eq
  have : k = n := by omega
  subst k
  rcases hk with rfl|rfl
  · exact Submodule.mem_span_singleton_self _
  · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)

end QINilpotent.PaperII.Bigrading
