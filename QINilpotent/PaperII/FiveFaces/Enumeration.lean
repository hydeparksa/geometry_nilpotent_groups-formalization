module

public import QINilpotent.PaperII.Absolute.Module
public import QINilpotent.PaperII.SymplecticAction.Five

/-! The ordered simple systems underlying the five diagrams. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
    {p q m n k₁ : ℕ}

omit [FiniteDimensional ℝ V] in
theorem pair_inj (v : α ≠ β) : Function.Injective ![α,β] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [v,v.symm]

omit [FiniteDimensional ℝ V] in
theorem pair_range (α β : T →ₗ[ℝ] ℝ) : Set.range ![α,β] = {α,β} := by
  ext x
  simp
  tauto

omit [FiniteDimensional ℝ V] in
theorem triple_range (α β γ : T →ₗ[ℝ] ℝ) : Set.range ![α,β,γ] = {α,β,γ} := by
  ext x
  simp
  tauto

theorem Chain3.inj (c : Chain3 M D α β γ p q) (u : 0 < p) :
    Function.Injective ![α,β,γ] := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [c.first_ne,c.first_ne.symm,c.last_ne u,(c.last_ne u).symm,c.ends_ne,c.ends_ne.symm]

theorem Chain3.nodes_in (c : Chain3 M D α β γ p q) (i : Fin 3) :
    ![α,β,γ] i ∈ nodes M D := c.subset (by rw [← triple_range]; exact mem_range_self i)

theorem TripleEdge.ne (b : TripleEdge M D α β) : α ≠ β :=
  distinct b.short.1 (b.bond.negative (by decide) (ne_of_positive b.short.1))

end QINilpotent.PaperII.Higher
