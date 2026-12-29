module

public import QINilpotent.PaperII.PeriodicTest.Invariant

/-! The matrix form and the cocycle identity exclude any non-zero invariant functional on a positive layer. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
variable [CharZero K] {f : Evaluation s} {C : LinearMap.BilinForm K L}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : Realisation V A o) (r : R.Independent)
include R r

theorem Fixed.vanish [FiniteDimensional K L] (k : Fixed o n φ)
    (h : Model D s o) (f : Evaluation s) (c : D.Scalar) (p : 0 < n)
    (m : u ∈ layer K A o n) : φ u = 0 := by
  by_cases z : n = 1
  · subst n
    exact k.vanish_one h m
  have b : 1 < n := by omega
  obtain ⟨C,g⟩ := descend R r h f b φ
  obtain ⟨t⟩ := D.extend c (g.invariant k h b)
  let B := t.B.comp f.map.toLinearMap f.map.toLinearMap
  have a : ∀ x y, B x y = B y x := fun x y => t.symm _ _
  have j : ∀ x y z, B ⁅x,y⁆ z = B x ⁅y,z⁆ := by
    intro x y z
    change t.B (f.map ⁅x,y⁆) (f.map z) = t.B (f.map x) (f.map ⁅y,z⁆)
    rw [LieHom.map_lie,LieHom.map_lie]
    exact t.inv _ (h.total_image f _) _ (h.total_image f _) _ (h.total_image f _)
  have e : ∀ x ∈ layer K A o (n-1), φ ⁅gen K A o,x⁆ = B (gen K A o) x := by
    intro x hx
    rw [← g _ (layer_extra _ _ _) _ hx]
    have w : f.map (gen K A o) ∈ D.P := by rw [f.letter]; exact h.extra
    exact (t.agrees _ w _ (h.image f hx)).symm
  let T : TraceTest o n φ := ⟨B,a,j,k.old,e⟩
  exact T.vanish b m

def Separates (f : Evaluation s) (o : ι) : Prop :=
  ∀ n : ℤ, 0 < n → ∀ u ∈ layer K A o n, f.map u = 0 → u ≠ 0 →
    ∃ φ : Positive K A →ₗ[K] K, Fixed o n φ ∧ φ u ≠ 0

theorem Model.injective [FiniteDimensional K L] (h : Model D s o)
    (f : Evaluation s) (c : D.Scalar) (q : Separates f o) (p : 0 < n)
    (a : u ∈ layer K A o n) (b : v ∈ layer K A o n) (e : f.map u = f.map v) : u = v := by
  by_contra g
  have m := Submodule.sub_mem _ a b
  obtain ⟨φ,k,t⟩ := q n p _ m (by rw [map_sub,e,sub_self]) (sub_ne_zero.mpr g)
  exact t (k.vanish R r h f c p m)

end QINilpotent.PaperII.PeriodicModel
