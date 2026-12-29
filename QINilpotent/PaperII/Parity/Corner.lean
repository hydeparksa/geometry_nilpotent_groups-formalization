module

public import QINilpotent.PaperII.Parity.Change
public import QINilpotent.PaperII.Parity.Reduction

/-! Only four coefficients are needed in the transformed coordinates.
The rectangle containing them is independent of the number of layers
as soon as the third diagonal factor is present. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}
    {d n r : ℕ} {D : ℤ}

theorem low_corner (hd : 1 ≤ d) (hr : 3 ≤ r) (hi : i ≤ 1) (hj : j ≤ 3) :
    coeff (sheared d r (d+1)) i j = coeff (sheared 1 3 2) i j := by
  refine coeff_eq (sheared_positive d r) (sheared_positive 1 3) ?_
  intro x y x0 hx y0 hy
  rw [sheared_count,sheared_count]
  split_ifs <;> omega

theorem ladder_unequal (hd : 2 ≤ d) (hr : 3 ≤ r) : Unequal (ladder r (d+1)) := by
  by_cases odd : (d:ℤ) % 2 = 1
  · obtain ⟨v,hv,he⟩ : ∃ v : ℤ, (v = 0 ∨ v = 1) ∧ (cornerHeight (d+1) + v) % 2 = 0 := by
      by_cases k : cornerHeight (d+1) % 2 = 0
      · exact ⟨0,Or.inl rfl,by omega⟩
      exact ⟨1,Or.inr rfl,by omega⟩
    have low : coeff (sheared d r (d+1)) 0 v ≠ 0 := by
      rw [low_corner (by omega) hr (by decide) (by omega)]
      rcases hv with rfl|rfl <;> decide
    have hit := corner_nonzero d r low
    simp only [mul_zero,sub_zero] at hit
    exact ⟨_,_,by omega,Int.even_iff.mpr (by omega),Int.even_iff.mpr he,hit⟩
  obtain ⟨v,hv,he⟩ : ∃ v : ℤ, (v = 0 ∨ v = 3) ∧ (cornerHeight (d+1) - d + v) % 2 = 0 := by
    by_cases k : (cornerHeight (d+1) - d) % 2 = 0
    · exact ⟨0,Or.inl rfl,by omega⟩
    exact ⟨3,Or.inr rfl,by omega⟩
  have low : coeff (sheared d r (d+1)) 1 v ≠ 0 := by
    rw [low_corner (by omega) hr (by decide) (by omega)]
    rcases hv with rfl|rfl <;> decide
  have hit := corner_nonzero d r low
  simp only [mul_one] at hit
  exact ⟨_,_,by omega,Int.even_iff.mpr (by omega),Int.even_iff.mpr he,hit⟩

theorem short_ladder : Witnesses (ladder 2 3) :=
  ⟨3,3,1,by decide,by decide,by decide,by decide,by decide,Or.inr ⟨rfl,rfl,rfl⟩⟩

theorem ladder_witnesses (h : Diagonal (ladder r (d+1))) (hd : 2 ≤ d) (hr : d ≤ r) :
    Witnesses (ladder r (d+1)) := by
  by_cases high : 3 ≤ r
  · exact witnesses h (ladder_unequal hd high)
  rw [show d = 2 by omega,show r = 2 by omega]
  exact short_ladder

/-- The arithmetic part of red:parity. The remaining input describes the
bidegrees when both cubic adjoints vanish and degree (3,2) survives. -/
theorem parity_of_shape (h : Edge P m) (g : Generated P)
    (shape : m = 2 → (3,2) ∈ P → ∃ d r : ℕ, 2 ≤ d ∧ d ≤ r ∧ P = ladder r (d+1)) :
    Witnesses P := by
  rcases h.reduce g with w | ⟨eq,a⟩
  · exact w
  obtain ⟨d,r,l,b,e⟩ := shape eq a
  subst P
  exact ladder_witnesses h.diagonal l b

end QINilpotent.PaperII.Parity
