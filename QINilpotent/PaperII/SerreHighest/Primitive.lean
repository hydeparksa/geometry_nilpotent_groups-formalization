module

public import QINilpotent.PaperII.SerreHighest.LowerWords

/-! A second highest vector of strictly positive loss would generate a proper non-zero submodule. -/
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
variable [Fintype ι]

theorem words_Y (e : u ∈ t.eig wt d) (k : ∀ i, t.Y i u = 0)
    (i : ι) (h : t.LowerWord u v) : t.Y i v ∈ t.words u := by
  induction h with
  | start => rw [k]; exact Submodule.zero_mem _
  | @next v j w ih =>
    obtain ⟨a,_,m⟩ := t.words_eig e w
    have r := DFunLike.congr_fun (t.yx i j) v
    rw [Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp] at r
    rw [sub_eq_iff_eq_add.mp r]
    refine (t.words u).add_mem ?_ (t.words_X j ih)
    split
    · rw [LinearMap.neg_apply,t.mem_eig.mp m]
      exact (t.words u).neg_mem ((t.words u).smul_mem _ (t.mem_words w))
    exact (t.words u).zero_mem

theorem words_stable (e : u ∈ t.eig wt d) (k : ∀ i, t.Y i u = 0) : t.Stable (t.words u) where
  x i _ h := t.words_X i h
  y i _ h := (show t.words u ≤ (t.words u).comap (t.Y i) from
    Submodule.span_le.mpr (fun _ m => t.words_Y e k i m)) h

structure Simple (P : Submodule K W) : Prop where
  stable : t.Stable P
  minimal : ∀ N : Submodule K W, N ≤ P → t.Stable N → N ≠ ⊥ → P ≤ N

theorem primitive_zero [CharZero K] (p : PositiveDatum A) (s : t.Simple P)
    (m : u ∈ P) (h : u ∈ t.eig wt 0) (n : u ≠ 0)
    (a : v ∈ P) (b : v ∈ t.eig wt d) (e : 0 < d) (k : ∀ i, t.Y i v = 0) : v = 0 := by
  by_contra r
  have q := s.minimal (t.words v) (t.words_le a s.stable) (t.words_stable b k)
    ((Submodule.ne_bot_iff _).mpr ⟨v,t.words_self v,r⟩)
  exact n (Submodule.disjoint_def.mp (t.words_disjoint p b e) u h (q m))

end Chevalley

end QINilpotent.PaperII.Serre
