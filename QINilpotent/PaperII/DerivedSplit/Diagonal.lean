module

public import QINilpotent.PaperII.DerivedSplit.Cartan
public import Mathlib.Algebra.Lie.Weights.Basic

/-! The derived algebra is spanned by simultaneous real eigenvectors for the derived torus. -/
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

variable (c : Chamber G D)

theorem root_span (N : Submodule ℝ (algebra c.closed))
    (h : ∀ (x : algebra c.closed) (α : T →ₗ[ℝ] ℝ), x.val ∈ rootSpace G T α → x ∈ N) :
    N = ⊤ := by
  let R := N.map (algebra c.closed).toSubmodule.subtype
  have le : derived (alg G) ≤ R := by
    apply derived_le
    intro X x Y y
    refine c.torus.root_induction c.closed (motive := fun A => br A Y ∈ R) x ?_ ?_ ?_
    · intro α A a
      refine c.torus.root_induction c.closed (motive := fun B => br A B ∈ R) y ?_ ?_ ?_
      · intro β B b
        exact ⟨⟨_,mem_derived a.1 b.1⟩,h _ (α+β) (root_bracket c.closed a b),rfl⟩
      · rw [map_zero]; exact R.zero_mem
      · intro U W u w
        rw [map_add]
        exact R.add_mem u w
    · rw [map_zero]; exact R.zero_mem
    · intro U W u w
      rw [map_add,LinearMap.add_apply]
      exact R.add_mem u w
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := le x.property
  exact (show y = x from Subtype.ext e) ▸ hy

noncomputable def axis : torus c →ₗ[ℝ] T :=
  LinearMap.codRestrict T
    ((algebra c.closed).toSubmodule.subtype.comp (torus c).toSubmodule.subtype)
    (fun H => H.property)

theorem diagonal (H : torus c) :
    (⨆ r : ℝ, (LieModule.toEnd ℝ (torus c) (algebra c.closed) H).eigenspace r) = ⊤ := by
  apply root_span c
  intro x α hx
  refine Submodule.mem_iSup_of_mem (α (axis c H)) ?_
  exact Module.End.mem_eigenspace_iff.mpr (Subtype.ext (hx.2 (axis c H)))

theorem triangularizable : LieModule.IsTriangularizable ℝ (torus c) (algebra c.closed) := by
  constructor
  intro H
  exact top_unique ((diagonal c H).ge.trans (iSup_mono fun _ =>
    Module.End.eigenspace_le_maxGenEigenspace))

end QINilpotent.PaperII.DerivedSplit
