module

public import QINilpotent.PaperII.HighestGraph.Frame

/-! The span of pairs obtained by applying the same lowering word to the two highest vectors. -/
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
variable (f : Frame P U q) (d : Data M D α U)

noncomputable def act (a : E) (A : V →L[ℝ] V) : Module.End ℝ (E × V) :=
  (LieAlgebra.ad ℝ E a).prodMap A.toLinearMap

omit [FiniteDimensional ℝ V] in
theorem act_apply (a b : E) (A : V →L[ℝ] V) (x : V) :
    act a A (b,x) = (⁅a,b⁆,A x) := rfl

omit [FiniteDimensional ℝ V] in
theorem commute (a b : E) (A B : V →L[ℝ] V) (z : E × V) :
    act a A (act b B z) = act ⁅a,b⁆ (br A B) z + act b B (act a A z) :=
  Prod.ext (leibniz_lie a b z.1) ((apply_br (rfl : br A B = br A B) z.2).trans (add_comm _ _))

noncomputable def descend (x : V) : List U → E × V
  | [] => (f.p,x)
  | u :: l => act (f.F u) (d.lower u) (descend x l)

noncomputable def graph (x : V) : Submodule ℝ (E × V) :=
  Submodule.span ℝ (Set.range (f.descend d x))

theorem pair (l : List U) : f.descend d x l ∈ f.graph d x :=
  Submodule.subset_span ⟨l,rfl⟩

theorem start : (f.p,x) ∈ f.graph d x := f.pair d []

theorem stable {a : E} {A : V →L[ℝ] V}
    (h : ∀ l, act a A (f.descend d x l) ∈ f.graph d x)
    {z : E × V} (g : z ∈ f.graph d x) : act a A z ∈ f.graph d x := by
  apply (show f.graph d x ≤ (f.graph d x).comap (act a A) from ?_) g
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact h l

theorem down (u : U) {z : E × V} (g : z ∈ f.graph d x) :
    act (f.F u) (d.lower u) z ∈ f.graph d x :=
  f.stable d (fun l => f.pair d (u :: l)) g

theorem left {z : E × V} (g : z ∈ f.graph d x) : z.1 ∈ P.P := by
  apply (show f.graph d x ≤ P.P.comap (LinearMap.fst ℝ E V) from ?_) g
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  change (f.descend d x l).1 ∈ P.P
  induction l with
  | nil => exact f.highest
  | cons u l ih => exact P.kp (f.low u) ih

end Frame

end QINilpotent.PaperII.RankOne
