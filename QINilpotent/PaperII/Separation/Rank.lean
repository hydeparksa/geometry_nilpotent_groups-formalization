module

public import QINilpotent.PaperII.Separation.Directions
public import Mathlib.Tactic.Module

/-! Separating directions exclude complex rank one. On such a
direction with nonzero symbol, complex scalar multiplication is
invertible, also after the output projection. -/
@[expose] public section
namespace QINilpotent.PaperII.Separation
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open QINilpotent.PaperII.Moments

variable {V E Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E}
    {y : V} {A : E →ₗ[ℝ] E} {z : Z}

theorem complex_zero {a b : ℝ} {u t : E} (n : ¬ (a = 0 ∧ b = 0))
    (p : a • u - b • t = 0) (q : b • u + a • t = 0) : u = 0 ∧ t = 0 := by
  have k : a^2 + b^2 ≠ 0 := by
    intro w
    exact n ⟨by nlinarith [sq_nonneg b],by nlinarith [sq_nonneg a]⟩
  have x : (a^2 + b^2) • u = 0 := by
    calc
      _ = a • (a • u - b • t) + b • (b • u + a • t) := by module
      _ = 0 := by rw [p,q,smul_zero,smul_zero,add_zero]
  have z : (a^2 + b^2) • t = 0 := by
    calc
      _ = a • (b • u + a • t) - b • (a • u - b • t) := by module
      _ = 0 := by rw [p,q,smul_zero,smul_zero,sub_zero]
  exact ⟨(smul_eq_zero.mp x).resolve_left k,(smul_eq_zero.mp z).resolve_left k⟩

theorem Spanning.rank (h : Spanning X) : NoRankOne X := by
  intro l r u t z b p q
  by_cases n : ∀ y, Separates X y → l y = 0 ∧ r y = 0
  · have a : Submodule.span ℝ {y | Separates X y} ≤ l.ker ⊓ r.ker :=
      Submodule.span_le.mpr fun y hy => n y hy
    rw [show Submodule.span ℝ {y | Separates X y} = ⊤ from h] at a
    exact Or.inl ⟨LinearMap.ext fun y => (a (Submodule.mem_top (x := y))).1,
      LinearMap.ext fun y => (a (Submodule.mem_top (x := y))).2⟩
  push Not at n
  obtain ⟨y,⟨A,hA,k⟩,s⟩ := n
  have d : ¬ (l y = 0 ∧ r y = 0) := by tauto
  have a := hA z
  have c := hA b
  rw [p,map_sub,map_smul,map_smul] at a
  rw [q,map_add,map_smul,map_smul] at c
  obtain ⟨x,w⟩ := complex_zero d a c
  have g : z = 0 := k z fun v => by rw [p,map_sub,map_smul,map_smul,x,w]; simp
  have f : b = 0 := k b fun v => by rw [q,map_add,map_smul,map_smul,x,w]; simp
  exact Or.inr (complex_zero d (by rw [← p,g,map_zero,LinearMap.zero_apply])
    (by rw [← q,f,map_zero,LinearMap.zero_apply]))

end QINilpotent.PaperII.Separation
