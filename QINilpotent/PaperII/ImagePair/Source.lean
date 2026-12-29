module

public import QINilpotent.PaperII.ImagePair.Setup

/-! The bracket rules of a two-node split diagram. -/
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

namespace Pair
variable (p : Pair M Y μ x α β a m n₀) (l : UnitLowering M α X) (r' : UnitLowering M β Z)

include l r' in
theorem letter (i : Bool) : UnitLowering M (pairOf α β i) (pairOf X Z i) := by
  cases i
  · exact l
  exact r'

include p l r' in
theorem middle (i j : Bool) :
    br ((pairOf X Z i)†) (pairOf X Z j) =
      if i = j then (coroot (pairOf α β i)).val else 0 := by
  by_cases e : i = j
  · rw [ite_eq_left e,← e]
    exact (letter l r' i).sl2 p.toChamber (ne_of_positive (p.mem i).1)
  rw [ite_eq_right e]
  refine different_nodes p.toChamber (p.mem i) (p.mem j) ?_ (letter l r' i).1 (letter l r' j).1
  cases i <;> cases j <;> first | exact p.diff | exact p.diff.symm | exact (e rfl).elim

include p in
theorem scale (i k : Bool) :
    (-pairOf α β k) (coroot (pairOf α β i)) = (pairRules a m n₀).scale i i k := by
  cases i <;> cases k <;>
    simp [pairRules,pairOf,p.bond.left,p.bond.right,coroot_value p.nz,coroot_value p.nz']

noncomputable def source : Source M Y μ x (pairRules a m n₀) where
  toSummit := p.toSummit
  F := pairOf X Z
  simple j := ⟨_,p.mem j,(letter l r' j).1⟩
  cover := by
    have d (j : Bool) : rootSpace M T (-pairOf α β j) ≤
        Submodule.span ℝ (Set.range (pairOf X Z)) := by
      intro A h
      obtain ⟨t,rfl⟩ := line_smul (letter l r' j).1 (letter l r' j).ne (p.lines (p.mem j)) h
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
    exact p.cases (d false) (d true)
  weight i j := by
    rw [p.middle l r']
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,mem_hSpace.mp p.top]
      cases i <;> simp [pairRules,pairOf,p.first,p.second]
    simp [h,pairRules]
  relation i j k := by
    rw [p.middle l r']
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,(letter l r' k).1.2,p.scale]
      rfl
    simp [h,pairRules]

end Pair

end QINilpotent.PaperII.Images
