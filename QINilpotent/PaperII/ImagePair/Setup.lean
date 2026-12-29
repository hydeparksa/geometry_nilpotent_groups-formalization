module

public import QINilpotent.PaperII.ImageAdjoint.Contradiction
public import QINilpotent.PaperII.DoublePath.Candidates

/-! The two simple generators. The first is short in the triple bond case. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Higher

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
variable {a : ℕ} {m n₀ : ℝ}

noncomputable def pairRules (a m n : ℝ) : Rules Bool where
  mark i j := if i = j then bif i then n else m else 0
  index _ _ k := k
  scale i j k := if i = j then if i = k then -2 else bif i then 1 else a else 0

def pairOf {D : Type*} (X Z : D) (i : Bool) := bif i then Z else X

structure Pair (M : Subgroup (V ≃ₗ[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ)
    (x : V) (α β : T →ₗ[ℝ] ℝ) (a : ℕ) (m n : ℝ) extends Frame M Y μ x where
  left : α ∈ nodes M Y
  right : β ∈ nodes M Y
  whole : nodes M Y = {α,β}
  bond : Bond α β a 1
  first : μ (coroot α) = m
  second : μ (coroot β) = n

namespace Pair
variable (p : Pair M Y μ x α β a m n₀)
include p

theorem nz : α ≠ 0 := ne_of_positive p.left.1

theorem nz' : β ≠ 0 := ne_of_positive p.right.1

theorem diff : α ≠ β := by
  intro r
  have t := p.bond.right
  rw [r,coroot_value p.nz'] at t
  norm_num at t

theorem mem (j : Bool) : pairOf α β j ∈ nodes M Y := by
  cases j
  · exact p.left
  exact p.right

theorem cases {P : (T →ₗ[ℝ] ℝ) → Prop} (l : P α) (r : P β) : ∀ γ ∈ nodes M Y, P γ := by
  rw [p.whole]
  rintro γ (e|e)
  · exact e.symm ▸ l
  exact (Set.mem_singleton_iff.mp e).symm ▸ r

end Pair

end QINilpotent.PaperII.Images
