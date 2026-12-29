module

public import QINilpotent.PaperII.Bigrading.Words

/-! In a band of width one on either side of the diagonal the length
determines a bidegree up to exchange. Generation and exchange therefore
determine the whole list once the last length is known. -/
@[expose] public section
namespace QINilpotent.PaperII.Bigrading
open Module Set Parity
open scoped ContDiff

variable {P : Multiset Parity.Degree} {a b k n : ℤ}

structure Banded (P : Multiset Parity.Degree) : Prop where
  width : ∀ a b, (a,b) ∈ P → a ≤ b+1 ∧ b ≤ a+1
  simple : ∀ a b, P.count (a,b) ≤ 1

theorem lengths (g : Generated P) (h : ∃ a b, (a,b) ∈ P ∧ a+b = n)
    (lo : 0 < k) (hi : k ≤ n) : ∃ a b, (a,b) ∈ P ∧ a+b = k := by
  suffices ∀ m : ℕ, n - m = k → ∃ a b, (a,b) ∈ P ∧ a+b = k by
    exact this (n-k).toNat (by omega)
  intro m
  induction m generalizing n with
  | zero =>
    intro d
    rwa [show k = n by omega]
  | succ m ih =>
    intro d
    obtain ⟨a,b,t,rfl⟩ := h
    apply ih (n := a+b-1) _ (by omega) (by omega)
    rcases g a b t (by omega) with u|u
    · exact ⟨_,_,u,by omega⟩
    · exact ⟨_,_,u,by omega⟩

theorem Banded.fill (l : Banded P) (g : Generated P)
    (s : ∀ i j, P.count (i,j) = P.count (j,i))
    (h : ∃ a b, (a,b) ∈ P ∧ a+b = n)
    (lo : 0 < a+b) (hi : a+b ≤ n) (w : a ≤ b+1 ∧ b ≤ a+1) : (a,b) ∈ P := by
  obtain ⟨x,y,t,e⟩ := lengths g h lo hi
  have v := l.width x y t
  rcases show x = a ∨ x = b by omega with rfl|rfl
  · rwa [show b = y by omega]
  rw [← Multiset.count_pos,s,Multiset.count_pos,show a = y by omega]
  exact t

theorem Banded.shape (l : Banded P) (g : Generated P) (p : Positive P)
    (s : ∀ i j, P.count (i,j) = P.count (j,i)) (e : (3,2) ∈ P) :
    ∃ d r : ℕ, 2 ≤ d ∧ d ≤ r ∧ P = ladder r (d+1) := by
  obtain ⟨⟨x,y⟩,h,m⟩ := P.toFinset.exists_max_image (fun w => w.1+w.2)
    ⟨_,Multiset.mem_toFinset.mpr e⟩
  have top : 5 ≤ x+y := m _ (Multiset.mem_toFinset.mpr e)
  let d := (x+y-1).toNat / 2
  let r := (x+y).toNat / 2
  refine ⟨d,r,by unfold d; omega,by unfold d r; omega,Multiset.ext.mpr ?_⟩
  rintro ⟨a,b⟩
  rw [ladder_count]
  unfold d r
  split
  · have u := l.fill (a := a) (b := b) g s ⟨x,y,Multiset.mem_toFinset.mp h,rfl⟩
      (by omega) (by omega) (by omega)
    exact le_antisymm (l.simple _ _) (Multiset.count_pos.mpr u)
  apply Multiset.count_eq_zero.mpr
  intro u
  have high : a+b ≤ x+y := m _ (Multiset.mem_toFinset.mpr u)
  have w := l.width a b u
  have z := p _ u
  dsimp only at z
  omega

end QINilpotent.PaperII.Bigrading
