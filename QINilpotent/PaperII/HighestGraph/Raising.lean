module

public import QINilpotent.PaperII.HighestGraph.Graph

/-! Move a raising operator to the right in a word. The first commutator preserves length, and the second one is a single lowering. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {E : Type*} [LieRing E] [LieAlgebra ℝ E]
    {P : PeriodicModel.Pair ℝ E} {q : ℝ} {a b : E}
namespace Frame
variable (f : Frame P U q) (d : Data M D α U) (h : Summit M D μ x) (t : μ (coroot α) = q)

include h t

theorem weight_pair (u v : U) :
    act ⁅f.R u,f.F v⁆ (br ((d.lower u)†) (d.lower v)) (f.p,x) =
       (⟪u,v⟫ * q) • (f.p,x) := by
  apply Prod.ext
  · exact f.weight u v
  change br _ _ x = _ • x
  rw [br_eq,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,d.kills h,map_zero,
    sub_zero,d.first_raising h,t]

theorem middle (u v : U) {z : E × V} (g : z ∈ f.graph d x) :
    act ⁅f.R u,f.F v⁆ (br ((d.lower u)†) (d.lower v)) z ∈ f.graph d x := by
  refine f.stable d ?_ g
  intro l
  induction l with
  | nil =>
    rw [descend,f.weight_pair d h t]
    exact (f.graph d x).smul_mem _ (f.start d)
  | cons w l ih =>
    rw [descend,commute,f.mixed,d.mixedParameter_lower]
    exact (f.graph d x).add_mem (f.down d _ (f.pair d l)) (f.down d _ ih)

theorem up (u : U) {z : E × V} (g : z ∈ f.graph d x) :
    act (f.R u) ((d.lower u)†) z ∈ f.graph d x := by
  refine f.stable d ?_ g
  intro l
  induction l with
  | nil =>
    rw [descend,act_apply,f.kill,d.kills h]
    exact (f.graph d x).zero_mem
  | cons w l ih =>
    rw [descend,commute]
    exact (f.graph d x).add_mem (f.middle d h t u w (f.pair d l)) (f.down d _ ih)

end Frame

end QINilpotent.PaperII.RankOne
