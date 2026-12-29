module

public import QINilpotent.PaperII.PeriodicTest.Fixed

/-! Centrality makes the bracket of lifts independent of both choices, before any scalar functional is applied. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
variable [Fintype ι] {φ : Positive K A →ₗ[K] K}
variable [CharZero K] {f : Evaluation s} {C : LinearMap.BilinForm K L}

def Represents (f : Evaluation s) (o : ι) (n : ℤ)
    (φ : Positive K A →ₗ[K] K) (C : LinearMap.BilinForm K L) :=
  ∀ u ∈ layer K A o 1, ∀ v ∈ layer K A o (n-1), C (f.map u) (f.map v) = φ ⁅u,v⁆

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : Realisation V A o) (r : R.Independent)
include R r

theorem lift_bracket {x y : Positive K A} (a : u ∈ layer K A o n) (b : v ∈ layer K A o m)
    (p : x ∈ layer K A o n) (q : y ∈ layer K A o m)
    (e : f.map x = f.map u) (g : f.map y = f.map v) : ⁅x,y⁆ = ⁅u,v⁆ := by
  have t := f.central R r (Submodule.sub_mem _ p a) (by rw [map_sub,e,sub_self]) y
  have k := f.central R r (Submodule.sub_mem _ q b) (by rw [map_sub,g,sub_self]) u
  rw [lie_sub,sub_eq_zero] at t k
  rw [← lie_skew x y,t,lie_skew,k]

attribute [local instance 100] LieRing.ofAssociativeRing

theorem descend (h : Model D s o) (f : Evaluation s) (p : 1 < n)
    (φ : Positive K A →ₗ[K] K) : ∃ C, Represents f o n φ C := by
  obtain ⟨a,t⟩ := h.section_map f (show (0:ℤ) < 1 by decide)
  obtain ⟨b,w⟩ := h.section_map f (show 0 < n-1 by omega)
  let c : LinearMap.BilinForm K (Positive K A) :=
    (φ.compRight K).comp (ad K _).toLinearMap
  refine ⟨c.comp a b,?_⟩
  intro u m v k
  obtain ⟨e,g⟩ := t _ (h.image f m)
  obtain ⟨j,l⟩ := w _ (h.image f k)
  exact congrArg φ (lift_bracket R r m k e j g l)

end QINilpotent.PaperII.PeriodicModel
