module

public import QINilpotent.PaperII.FaceQuotient.Only

/-! The raising operators strictly decrease the multidegree height on each stratum. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {W ι : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {P Q : Submodule ℝ W} {X : ι → W →L[ℝ] W} {x y z w : W}

inductive FiniteHeight (X : ι → W →L[ℝ] W) : W → Prop
  | zero : FiniteHeight X 0
  | step {z : W} : (∀ i, FiniteHeight X (X i z)) → FiniteHeight X z

namespace FiniteHeight

omit [FiniteDimensional ℝ W] in
theorem add (h : FiniteHeight X z) (k : FiniteHeight X w) : FiniteHeight X (z+w) := by
  induction h generalizing w with
  | zero => rwa [zero_add]
  | step h ih =>
    cases k with
    | zero => rw [add_zero]; exact .step h
    | step k => exact .step fun i => by rw [map_add]; exact ih i (k i)

omit [FiniteDimensional ℝ W] in
theorem smul (h : FiniteHeight X z) (r : ℝ) : FiniteHeight X (r • z) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | step _ ih => exact .step fun i => by rw [map_smul]; exact ih i

def subspace (X : ι → W →L[ℝ] W) : Submodule ℝ W where
  carrier := {z | FiniteHeight X z}
  zero_mem' := .zero
  add_mem' := add
  smul_mem' := fun r _ h => smul h r

omit [FiniteDimensional ℝ W] in
theorem detects (h : FiniteHeight X z) (u : z ∈ Q) (t : ∀ i, X i ∈ preserving Q)
    (k : ∀ y ∈ Q, (∀ i, X i y = 0) → y = 0) : z = 0 := by
  induction h with
  | zero => rfl
  | step _ ih => exact k _ u fun i => ih i (t i _ u)

end FiniteHeight

end QINilpotent.PaperII.Higher
