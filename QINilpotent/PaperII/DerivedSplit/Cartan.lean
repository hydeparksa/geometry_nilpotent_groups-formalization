module

public import QINilpotent.PaperII.DerivedSplit.Semisimple
public import Mathlib.Algebra.Lie.CartanSubalgebra

/-! The derived algebra as a real Lie algebra. A self-centralising symmetric torus is its own Lie normaliser. -/
@[expose] public section
namespace QINilpotent.PaperII.DerivedSplit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge SimpleRoots
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

noncomputable def algebra (c : ClosedGroup G) : LieSubalgebra ℝ (V →L[ℝ] V) :=
  ⟨derived (alg G),by intro X Y x y; exact (closed_alg c).ideal.closed x y⟩

theorem algebra_semisimple (c : ClosedGroup G) (p : PolarGroup G) :
    LieAlgebra.IsSemisimple ℝ (algebra c) :=
  semisimple _ (stable_alg c p).derived_stable (perfect (closed_alg c) (stable_alg c p))

variable (c : Chamber G D)

noncomputable def torus : LieSubalgebra ℝ (algebra c.closed) where
  toSubmodule := T.comap (algebra c.closed).toSubmodule.subtype
  lie_mem' := by
    intro x y u v
    change br x.val y.val ∈ T
    rw [c.torus.comm (show x.val ∈ T from u) (show y.val ∈ T from v)]
    exact T.zero_mem

theorem torus_abelian : IsLieAbelian (torus c) :=
  ⟨fun x y => Subtype.ext (Subtype.ext (c.torus.comm x.property y.property))⟩

include c in
theorem normal_commute (y : Y ∈ T) (z : br X Y ∈ T) : br X Y = 0 := by
  have t := c.torus.comm y z
  apply frob_zero
  have e := frob_br Y X (br X Y)
  rw [c.torus.sym y,t,map_zero,br_skew Y X,map_neg,LinearMap.neg_apply,neg_eq_zero] at e
  exact e

theorem cartan (eq : rootSpace G T 0 = T) : (torus c).IsCartanSubalgebra := by
  have := torus_abelian c
  refine ⟨inferInstance,le_antisymm ?_ (torus c).le_normalizer⟩
  intro X hx
  change X.val ∈ T
  apply self_central c eq X.property
  intro Y y
  have t := ((torus c).mem_normalizer_iff X).mp hx (⟨Y,y.2⟩ : algebra c.closed) y.1
  exact normal_commute c y.1 t

end QINilpotent.PaperII.DerivedSplit
