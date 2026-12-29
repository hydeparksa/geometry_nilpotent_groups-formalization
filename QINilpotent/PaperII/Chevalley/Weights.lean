module

public import QINilpotent.PaperII.Chevalley.Relations

/-! All positive words have the prescribed joint weight. The zero space in each half is the torus. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι]

theorem weight_word (i : ι) (h : Word s.X d x) :
    ⁅s.H i,x⁆ = (mark A i d : K) • x := by
  induction h with
  | letter j => rw [s.hx,mark_unit]
  | bracket _ _ a b => rw [leibniz_lie,a,b,smul_lie,lie_smul,mark_add,Int.cast_add,add_smul]

theorem weight (i : ι) (h : x ∈ piece K s.X d) :
    ⁅s.H i,x⁆ = (mark A i d : K) • x := by
  refine Submodule.span_induction (p := fun y _ => ⁅s.H i,y⁆ = (mark A i d : K) • y)
    (fun _ m => s.weight_word i m) ?_ ?_ ?_ h
  · rw [lie_zero,smul_zero]
  · intro x y _ _ a b
    rw [lie_add,a,b,smul_add]
  · intro t x _ a
    rw [lie_smul,a,smul_comm]

omit [Fintype ι] in
theorem torus_zero (i : ι) (h : x ∈ s.torus) : ⁅s.H i,x⁆ = 0 := by
  refine Submodule.span_induction (p := fun y _ => ⁅s.H i,y⁆ = 0) ?_ (lie_zero _) ?_ ?_ h
  · rintro _ ⟨j,rfl⟩
    exact s.hh i j
  · intro x y _ _ a b
    rw [lie_add,a,b,add_zero]
  · intro t x _ a
    rw [lie_smul,a,smul_zero]

def half (d : ι → ℤ) := if d = 0 then s.torus else piece K s.X d

@[simp] theorem half_zero : s.half 0 = s.torus := ite_eq_left rfl

theorem piece_le_half (d) : piece K s.X d ≤ s.half d := by
  by_cases n : d = 0
  · have b : piece K s.X d = ⊥ := by
      by_contra hb
      exact piece_ne_zero hb n
    exact b.le.trans bot_le
  rw [half,ite_eq_right n]

theorem half_weight (i : ι) (h : x ∈ s.half d) :
    ⁅s.H i,x⁆ = (mark A i d : K) • x := by
  unfold half at h
  split at h
  · subst d
    simp [s.torus_zero i h,mark]
  exact s.weight i h

theorem half_support (h : s.half d ≠ ⊥) : 0 ≤ d := by
  unfold half at h
  split at h
  · exact le_of_eq (by symm; assumption)
  exact piece_nonneg h

end Chevalley

end QINilpotent.PaperII.Serre
