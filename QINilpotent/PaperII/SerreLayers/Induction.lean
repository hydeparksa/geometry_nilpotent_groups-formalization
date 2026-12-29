module

public import QINilpotent.PaperII.SerreLayers.Bracket

/-! Induction by homogeneous brackets and the simple generators of degree zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {A : Datum ι}
    {u v w : Positive K A} {D : LieDerivation K (Positive K A) (Positive K A)}
    [DecidableEq ι] {d e f : ι → ℤ}
variable {o : ι} {p q : (ι → ℤ) → Prop}

theorem act_word_zero {N : Submodule K (Positive K A)}
    (m : ∀ i : Node o, ∀ z ∈ N, ⁅gen K A i.val,z⁆ ∈ N)
    (w : Word (gen K A) d u) (p : d o = 0) : ∀ z ∈ N, ⁅u,z⁆ ∈ N := by
  induction w with
  | letter i =>
    have n : i ≠ o := by
      intro t
      simp [t] at p
    exact m ⟨i,n⟩
  | @bracket d e x y hx hy a b =>
    have g : 0 ≤ d o := hx.nonneg o
    have t : 0 ≤ e o := hy.nonneg o
    change d o + e o = 0 at p
    specialize a (by omega)
    specialize b (by omega)
    intro z h
    rw [lie_lie]
    exact N.sub_mem (a _ (b z h)) (b _ (a z h))

theorem layer_le_induction (N : ℤ → Submodule K (Positive K A))
    (g : gen K A o ∈ N 1)
    (step : ∀ a, 0 < a → ∀ i : Node o, ∀ x ∈ N a, ⁅gen K A i.val,x⁆ ∈ N a)
    (bracket : ∀ a b, 0 < a → 0 < b → ∀ x ∈ N a, ∀ y ∈ N b, ⁅x,y⁆ ∈ N (a+b))
    (p : 0 < a) : layer K A o a ≤ N a := by
  refine block_le (fun d e => piece_le ?_)
  intro x w
  subst a
  induction w with
  | letter i =>
    have t : i = o := by
      by_contra n
      simp [Ne.symm n] at p
    simpa [t] using g
  | @bracket d e x y hx hy f k =>
    have hd : 0 ≤ d o := hx.nonneg o
    have he : 0 ≤ e o := hy.nonneg o
    change 0 < d o + e o at p
    rw [Pi.add_apply]
    by_cases t : d o = 0
    · have h : 0 < e o := by omega
      rw [t,zero_add]
      exact act_word_zero (step _ h) hx t y (k h)
    have h : 0 < d o := by omega
    by_cases r : e o = 0
    · rw [r,add_zero,← lie_skew]
      exact Submodule.neg_mem _ (act_word_zero (step _ h) hy r x (f h))
    have l : 0 < e o := by omega
    exact bracket _ _ h l x (f h) y (k l)

end QINilpotent.PaperII.Serre
