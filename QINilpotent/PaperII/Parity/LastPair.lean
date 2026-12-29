module

public import QINilpotent.PaperII.Parity.Rows

/-! Near (2m,2), remove the two factors for x and the last first-row
word. Only one pair can contribute to the penultimate coefficient. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}

theorem Edge.remove (h : Edge P m) :
    ∃ Q, P = (1,0) ::ₘ ((m : ℤ),1) ::ₘ Q ∧ Above Q ∧
      ∀ i : ℤ, Q.count (i,1) = if 0 ≤ i ∧ i < m then 1 else 0 := by
  obtain ⟨R,e⟩ := exists_cons_of_mem (show (1,0) ∈ P by rw [← count_pos,h.axis]; decide)
  have high : Above R := by
    refine ⟨(e ▸ h.pos : Positive ((1,0) ::ₘ R)).tail,?_⟩
    rintro ⟨a,b⟩ m
    have d := h.pos _ (e.symm ▸ mem_cons_of_mem m)
    have z := h.axis a
    rw [e,count_cons] at z
    dsimp only at d ⊢
    by_contra! n
    have : b = 0 := by omega
    subst b
    rw [← count_pos] at m
    simp only [Prod.mk.injEq,and_true] at z
    omega
  have row (i : ℤ) := h.row i
  simp only [e,count_cons,Prod.mk.injEq,one_ne_zero,and_false,↓reduceIte,add_zero] at row
  obtain ⟨Q,q⟩ := exists_cons_of_mem (show ((m:ℤ),1) ∈ R by
    rw [← count_pos,row,ite_eq_left (by omega)]; decide)
  subst R
  refine ⟨Q,e,high.tail,fun i => ?_⟩
  have eq := row i
  rw [count_cons] at eq
  simp only [Prod.mk.injEq,and_true] at eq
  split_ifs at eq ⊢ <;> omega

theorem Edge.corner (h : Edge P m) (l : (2*(m:ℤ)-1,2) ∉ P) (r : (2*(m:ℤ),2) ∉ P) :
    coeff P (2*m) 2 = -1 := by
  obtain ⟨Q,e,g,hq⟩ := h.remove
  have low : ∀ p ∈ Q, p.2 = 1 → p.1 < m := by
    rintro ⟨a,b⟩ y e
    change b = 1 at e
    subst b
    rw [← count_pos,hq] at y
    dsimp only
    split at y <;> omega
  have sub : Q ⊆ P := e.symm ▸ fun _ t => mem_cons_of_mem (mem_cons_of_mem t)
  have x := g.second low (mt (@sub _) l) le_rfl
  have y := g.second low (mt (@sub _) r) (by omega)
  have hm := h.length
  rw [e,coeff_cons]
  dsimp only
  rw [sub_zero,coeff_cons,coeff_cons ((m:ℤ),1) Q (2*m-1)]
  dsimp only
  rw [y,x,show (2:ℤ)-1=1 by decide,g.first,g.first,hq,hq,
    ite_eq_right (by omega),ite_eq_left (by omega)]
  decide

end QINilpotent.PaperII.Parity
