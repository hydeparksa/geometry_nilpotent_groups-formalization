module

public import QINilpotent.PaperII.LayerCocycle.Vanish
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! The two alternating matrix spaces and the trace pairing in Paper II §13. The ambient Lie algebra may be the full matrix algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {x y z a b : L} {n m : ℤ}

structure Pair (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] where
  k : Submodule K L
  P : Submodule K L
  kk : ∀ {x y}, x ∈ k → y ∈ k → ⁅x,y⁆ ∈ k
  kp : ∀ {x y}, x ∈ k → y ∈ P → ⁅x,y⁆ ∈ P
  pp : ∀ {x y}, x ∈ P → y ∈ P → ⁅x,y⁆ ∈ k
  simple : ∀ N : Submodule K L, N ≤ P → (∀ x ∈ k, ∀ y ∈ N, ⁅x,y⁆ ∈ N) → N ≠ ⊥ → P ≤ N
  T : LinearMap.BilinForm K L
  symm : ∀ x y, T x y = T y x
  inv : ∀ x y z, T ⁅x,y⁆ z = T x ⁅y,z⁆
  orthogonal : ∀ {x y}, x ∈ k → y ∈ P → T x y = 0
  regularK : (T.restrict k).Nondegenerate
  regularP : (T.restrict P).Nondegenerate

namespace Pair
variable (D : Pair K L)

theorem pk (h : x ∈ D.P) (q : y ∈ D.k) : ⁅x,y⁆ ∈ D.P := by
  rw [← lie_skew]
  exact D.P.neg_mem (D.kp q h)

theorem skew (x y z : L) : D.T y ⁅x,z⁆ = -D.T ⁅x,y⁆ z := by
  rw [← D.inv,← lie_skew y x,map_neg,LinearMap.neg_apply]

theorem separate (h : x ∈ D.k) (m : ∀ y ∈ D.k, D.T x y = 0) : x = 0 := by
  have t : (⟨x,h⟩ : D.k) = 0 := D.regularK.1 _ (fun y => m y y.property)
  exact congrArg Subtype.val t

theorem disjoint : Disjoint D.k D.P := by
  refine Submodule.disjoint_def.mpr (fun x hx hp => D.separate hx ?_)
  intro y hy
  rw [D.symm]
  exact D.orthogonal hy hp

def part (n : ℤ) := if Even n then D.k else D.P

@[simp] theorem part_one : D.part 1 = D.P := by simp [part]
@[simp] theorem part_zero : D.part 0 = D.k := by simp [part]

theorem k_part (h : x ∈ D.k) (m : y ∈ D.part n) : ⁅x,y⁆ ∈ D.part n := by
  unfold part at m ⊢
  split at m
  · rw [ite_eq_left (by assumption)]; exact D.kk h m
  rw [ite_eq_right (by assumption)]; exact D.kp h m

theorem part_lie (h : x ∈ D.part n) (k : y ∈ D.part m) : ⁅x,y⁆ ∈ D.part (n+m) := by
  by_cases a : Even n <;> by_cases b : Even m <;>
    simp [part,Int.even_add,a,b] at h k ⊢
  · exact D.kk h k
  · exact D.kp h k
  · exact D.pk h k
  · exact D.pp h k

end Pair

end QINilpotent.PaperII.PeriodicModel
