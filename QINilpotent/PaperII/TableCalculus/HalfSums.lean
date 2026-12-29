module

public import QINilpotent.PaperII.TableCalculus.Triples

/-! An odd coordinate forces a half-sum of three signs. No third spin layer can occur. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem bit {x : ℤ} (p : (1-2*x)^2 < 3^2) : x = 0 ∨ x = 1 := by
  have t := abs_lt_of_sq_lt_sq' p (by omega)
  omega

theorem classifySpin (a : Option (Fin 3) → ℤ) (h : a none = 1)
    (k : bThreeScale.norm a ≤ 4) : a ∈ spin := by
  let x := a (some 0)
  let y := a (some 1)-a (some 0)
  let z := a (some 2)-a (some 1)
  have f : a = tuple 1 ![x,x+y,x+y+z] := by
    funext j
    cases j with
    | none => exact h
    | some j => fin_cases j <;> simp [x,y,z]
  have t : (1-2*x)^2 + (1-2*y)^2 + (1-2*z)^2 + 1 ≤ 8 := by
    have r := spin_form a
    rw [h] at r
    dsimp [x,y,z]
    linarith
  have u := bit (x := x) (by linarith [sq_nonneg (1-2*y),sq_nonneg (1-2*z)])
  have v := bit (x := y) (by linarith [sq_nonneg (1-2*x),sq_nonneg (1-2*z)])
  have w := bit (x := z) (by linarith [sq_nonneg (1-2*x),sq_nonneg (1-2*y)])
  rw [f]
  rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w <;> rw [u,v,w] <;> decide

theorem heightSpin (a : Option (Fin 3) → ℤ) (k : bThreeScale.norm a ≤ 4) :
    a none ≤ 2 := by
  have t := spin_form a
  have b : a none ^ 2 < 3^2 := by
    linarith [sq_nonneg (a none - 2 * a (some 0)),
      sq_nonneg (a none + 2 * a (some 0) - 2 * a (some 1)),
      sq_nonneg (a none + 2 * a (some 1) - 2 * a (some 2))]
  have v := abs_lt_of_sq_lt_sq' b (by omega)
  omega

end Table

end QINilpotent.PaperII.Higher
