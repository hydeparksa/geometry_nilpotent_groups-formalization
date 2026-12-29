module

public import QINilpotent.PaperII.TableCalculus.Roots

/-! Small sums of squares give finite boxes for the possible coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

def centred (n : ℕ) (i : Fin (2*n+1)) : ℤ := (i.val:ℤ)-n

theorem box {x : ℤ} (n : ℕ) (p : x^2 < ((n:ℤ)+1)^2) :
    ∃ i : Fin (2*n+1), x = centred n i := by
  have v := abs_lt_of_sq_lt_sq' p (by omega)
  refine ⟨⟨(x+n).toNat,by omega⟩,?_⟩
  unfold centred
  dsimp
  omega

theorem pair (v : Fin 2 → ℤ) : v = ![v 0,v 1] := by
  funext i; fin_cases i <;> rfl

theorem triple (v : Fin 3 → ℤ) : v = ![v 0,v 1,v 2] := by
  funext i; fin_cases i <;> rfl

theorem classifyA (v : Fin 2 → ℤ) (p : qa (v 0) (v 1) ≤ 2) :
    v = 0 ∨ v ∈ rootsA := by
  unfold qa at p
  obtain ⟨x,g⟩ := box (x := v 0) 1 (by norm_num; nlinarith [sq_nonneg (v 0-2*v 1)])
  obtain ⟨y,h⟩ := box (x := v 1) 1 (by norm_num; nlinarith [sq_nonneg (2*v 0-v 1)])
  have t : ∀ i j, qa (centred 1 i) (centred 1 j) ≤ 2 →
      ![centred 1 i,centred 1 j] = 0 ∨ ![centred 1 i,centred 1 j] ∈ rootsA := by decide
  rw [pair v,g,h]
  exact t x y (by rw [← g,← h]; exact p)

theorem classifyG (v : Fin 2 → ℤ) (p : qg (v 0) (v 1) ≤ 6) :
    v = 0 ∨ v ∈ rootsG := by
  unfold qg at p
  obtain ⟨x,g⟩ := box (x := v 0) 3 (by norm_num; nlinarith [sq_nonneg (v 0-2*v 1)])
  obtain ⟨y,h⟩ := box (x := v 1) 2 (by norm_num; nlinarith [sq_nonneg (2*v 0-3*v 1)])
  have t : ∀ i j, qg (centred 3 i) (centred 2 j) ≤ 6 →
      ![centred 3 i,centred 2 j] = 0 ∨ ![centred 3 i,centred 2 j] ∈ rootsG := by decide
  rw [pair v,g,h]
  exact t x y (by rw [← g,← h]; exact p)

end Table

end QINilpotent.PaperII.Higher
