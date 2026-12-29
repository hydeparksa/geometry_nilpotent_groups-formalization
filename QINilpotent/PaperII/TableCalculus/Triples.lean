module

public import QINilpotent.PaperII.TableCalculus.Box

/-! Exhaustion of the two rank-three systems in even layers. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem classifyB (v : Fin 3 → ℤ) (p : qb (v 0) (v 1) (v 2) ≤ 2) :
    v = 0 ∨ v ∈ vecB := by
  unfold qb at p
  have t := sq_nonneg (v 0 - (v 1 - v 0))
  have a := sq_nonneg (v 0 - (v 2 - v 1))
  have b := sq_nonneg ((v 1 - v 0) - (v 2 - v 1))
  obtain ⟨x,g⟩ := box (x := v 0) 1 (by norm_num; nlinarith [sq_nonneg (v 1 - v 0),sq_nonneg (v 2 - v 1)])
  obtain ⟨y,h⟩ := box (x := v 1) 1 (by norm_num; nlinarith [sq_nonneg (v 2 - v 1)])
  obtain ⟨z,f⟩ := box (x := v 2) 1 (by norm_num; nlinarith)
  have l : ∀ i j k, qb (centred 1 i) (centred 1 j) (centred 1 k) ≤ 2 →
      ![centred 1 i,centred 1 j,centred 1 k] = 0 ∨
      ![centred 1 i,centred 1 j,centred 1 k] ∈ vecB := by decide
  rw [triple v,g,h,f]
  exact l x y z (by rw [← g,← h,← f]; exact p)

theorem classifyC (v : Fin 3 → ℤ) (p : qc (v 0) (v 1) (v 2) ≤ 4) :
    v = 0 ∨ v ∈ rootsC := by
  unfold qc at p
  have t := sq_nonneg (v 0 - (v 1 - v 0))
  have a := sq_nonneg (v 0 - (2*v 2 - v 1))
  have b := sq_nonneg ((v 1 - v 0) - (2*v 2 - v 1))
  obtain ⟨x,g⟩ := box (x := v 0) 2 (by norm_num; nlinarith [sq_nonneg (v 1 - v 0),sq_nonneg (2*v 2 - v 1)])
  obtain ⟨y,h⟩ := box (x := v 1) 2 (by norm_num; nlinarith [sq_nonneg (2*v 2 - v 1)])
  obtain ⟨z,f⟩ := box (x := v 2) 1 (by norm_num; nlinarith)
  have l : ∀ i j k, qc (centred 2 i) (centred 2 j) (centred 1 k) ≤ 4 →
      ![centred 2 i,centred 2 j,centred 1 k] = 0 ∨
      ![centred 2 i,centred 2 j,centred 1 k] ∈ rootsC := by decide
  rw [triple v,g,h,f]
  exact l x y z (by rw [← g,← h,← f]; exact p)

end Table

end QINilpotent.PaperII.Higher
