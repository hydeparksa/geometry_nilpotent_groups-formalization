module

public import QINilpotent.PaperI.IntrinsicTriple.Fourth

/-! Vanishing on three stable inputs propagates to any two of the three slots. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {m : U →ₗ[ℝ] W →ₗ[ℝ] Z} {E K : Submodule ℝ U}
    (read : Reads t β m E) (h : StableBracket F β K)

def Vanishes (t : Triple U Z) (A B D : Submodule ℝ U) :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ D, t.T x y z = 0

include read

theorem Reads.pair_zero {A B D J : Submodule ℝ U} (le : map₂ β D J ≤ map₂ β A B)
    (zero : Vanishes t E A B) : Vanishes t E D J := by
  intro x hx y hy z hz
  have hh : map₂ β A B ≤ LinearMap.ker (m x) := by
    refine map₂_le.mpr fun a ha b hb => LinearMap.mem_ker.mpr ?_
    rw [← read x hx]
    exact zero x hx a ha b hb
  rw [read x hx]
  exact hh (le (apply_mem_map₂ β hy hz))

theorem Reads.propagate (sat : map₂ β E ⊤ = map₂ β E E)
    (zero : Vanishes t E E E) :
    Vanishes t E ⊤ E ∧ Vanishes t ⊤ E E := by
  have hh := read.pair_zero sat.le zero
  have hs : Vanishes t E ⊤ E := by
    intro x hx y hy z hz
    rw [t.skew,hh x hx z hz y hy,neg_zero]
  refine ⟨hs,?_⟩
  intro x hx y hy z hz
  have he := t.cyclic x y z
  rwa [hh y hy z hz x hx,hs z hz x hx y hy,add_zero,add_zero] at he

end QINilpotent.PaperI.Detection
