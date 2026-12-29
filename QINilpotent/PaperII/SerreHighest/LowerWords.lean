module

public import QINilpotent.PaperII.SerreHighest.Weights

/-! The lowering words on a weight vector. Starting strictly below the highest weight, they cannot reach it. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
variable {W : Type*} [AddCommGroup W] [Module K W]
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Chevalley
variable (s : Chevalley K A L) (t : Chevalley K A (End K W)) {P : Submodule K W}
variable {u v w : W} {wt : ι → K} {n : ℕ}

inductive LowerWord (u : W) : W → Prop
  | start : LowerWord u u
  | next {v : W} (i : ι) : LowerWord u v → LowerWord u (t.X i v)

def words (u : W) := Submodule.span K {v | t.LowerWord u v}

theorem mem_words (h : t.LowerWord u v) : v ∈ t.words u := Submodule.subset_span h

theorem words_self (u : W) : u ∈ t.words u := t.mem_words .start

theorem words_X (i : ι) (h : v ∈ t.words u) : t.X i v ∈ t.words u :=
  (show t.words u ≤ (t.words u).comap (t.X i) from
    Submodule.span_le.mpr (fun _ m => t.mem_words (.next i m))) h

theorem words_le (h : u ∈ P) (m : t.Stable P) : t.words u ≤ P := by
  apply Submodule.span_le.mpr
  intro x w
  change t.LowerWord u x at w
  induction w with
  | start => exact h
  | next i _ ih => exact m.x i _ ih

variable [Fintype ι]

theorem words_eig (e : u ∈ t.eig wt d) (h : t.LowerWord u v) :
    ∃ a : ι → ℤ, d ≤ a ∧ v ∈ t.eig wt a := by
  induction h with
  | start => exact ⟨d,le_rfl,e⟩
  | next i _ ih =>
    obtain ⟨a,p,k⟩ := ih
    exact ⟨a + unit i,p.trans (le_add_of_nonneg_right (unit_nonneg i)),t.eig_next i k⟩

theorem words_disjoint [CharZero K] (p : PositiveDatum A) (e : u ∈ t.eig wt d) (n : 0 < d) :
    Disjoint (t.eig wt 0) (t.words u) := by
  have a := (t.eig_independent p wt).disjoint_biSup
    (x := 0) (y := {a | d ≤ a}) (by exact not_le_of_gt n)
  refine a.mono_right (Submodule.span_le.mpr ?_)
  intro x m
  obtain ⟨a,h,k⟩ := t.words_eig e m
  exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem h k)

end Chevalley

end QINilpotent.PaperII.Serre
