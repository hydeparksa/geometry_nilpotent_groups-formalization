module

public import QINilpotent.PaperII.DoubleWall.Divisibility
public import QINilpotent.PaperII.DoubleWall.Frame

/-! Paper II §12, mult:rotation. The first two columns of
the table. No classification of real Clifford modules is required. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

variable (d : Pair G D α)
include d

theorem Pair.multiplicities :
    (multiplicity G (α+α) = 1 ∧ 2 ∣ multiplicity G α) ∨
    (multiplicity G (α+α) = 3 ∧ 4 ∣ multiplicity G α) ∨
    (multiplicity G (α+α) = 7 ∧ multiplicity G α = 8) := by
  have pos : 1 ≤ multiplicity G (α+α) := Submodule.one_le_finrank_iff.mpr d.long.2
  have div := d.divides
  rcases pos.eq_or_lt with h | h
  · rw [← h] at div
    exact .inl ⟨h.symm,div⟩
  obtain ⟨X,u⟩ := unit_exists d.short
  obtain ⟨A,a⟩ := unit_exists d.long
  obtain ⟨B,b,o⟩ := second_unit d.long h A
  obtain ⟨C,t⟩ := d.triple u a b o
  rcases t.three.eq_or_lt with e | e
  · rw [← e] at div
    exact .inr (.inl ⟨e.symm,div⟩)
  obtain ⟨W,f⟩ := d.fourth e A B C
  exact .inr (.inr (d.seven t f))

end QINilpotent.PaperII.DoubleWall
