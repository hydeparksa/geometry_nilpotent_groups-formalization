module

public import QINilpotent.PaperII.ImageAdjoint.Eigen

/-! Use the derived algebra as target. Its adjoint action has no fixed vectors, by perfectness and transpose stability. -/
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
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe w
variable {G L : Type*} {V : Type w} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β δ κ : T →ₗ[ℝ] ℝ}
    {x y z : V} {A X : V →L[ℝ] V}
variable {ι : Type*} {R : Rules ι}

namespace Source
variable (s : Source (fullGroup H.horizontal) Y μ x R)
    {B : V →L[ℝ] V} {m : s.Model B} {f : V →ₗ[ℝ] (V →L[ℝ] V)}
    (h : Intertwines s.peak (s.model m) f) (z : B ∈ derived (alg (fullGroup H.horizontal)))

noncomputable def intoDerived : V →ₗ[ℝ] (DerivedSplit.algebra s.closed) :=
  f.codRestrict _ (s.contained h z)

theorem ad_action (A : V →L[ℝ] V) (a : A ∈ derived (alg (fullGroup H.horizontal))) :
    Acts (s.intoDerived h z) A
      (LieAlgebra.ad ℝ (DerivedSplit.algebra s.closed) ⟨A,a⟩) := by
  refine ⟨fun u v => Subtype.ext (br_jacobi A u.val v.val),fun u => Subtype.ext ?_⟩
  exact (s.equivariant h a u).symm

theorem target : Target H (s.intoDerived h z) := by
  refine ⟨fun A a => ⟨_,s.ad_action h z A a⟩,fun u e => Subtype.ext ?_⟩
  have t := closed_alg s.closed
  have r := stable_alg s.closed s.polar
  have i := centre_disjoint r.derived_stable
  rw [perfect t r] at i
  apply Submodule.disjoint_def.mp i u.val _ u.property
  refine (mem_centre t.ideal.closed r.derived_stable).mpr ⟨u.property,fun A a => ?_⟩
  have le : br A u.val = 0 := congrArg Subtype.val (e A a _ (s.ad_action h z A a))
  rw [br_skew,le,neg_zero]

end Source

end QINilpotent.PaperII.Images
