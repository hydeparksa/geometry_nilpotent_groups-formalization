module

public import QINilpotent.PaperII.SimpleRoots.Centraliser

/-! A perfect transpose-stable matrix Lie algebra has no non-zero abelian ideal. Project onto the ideal for the Hilbert–Schmidt product. -/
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

theorem central_of_abelian (t : Stable T) (h : IdealIn U T)
    (a : ∀ X ∈ U, ∀ Y ∈ U, br X Y = 0) (x : X ∈ U) (y : Y ∈ T) :
    br X Y = 0 := by
  obtain ⟨B,hB,p⟩ := frob_projection U Y
  have eq : br X (Y-B) = br X Y := by rw [map_sub,a X x B hB,sub_zero]
  apply frob_zero
  have z := h.invariant (t (h.le x)) (h.reverse x y)
  exact (congrArg (fun Z => frob Z (br X Y)) eq.symm).trans
    ((frob_br X (Y-B) (br X Y)).trans (p _ z))

theorem abelian_bot (c : BracketClosed T) (t : Stable T) (p : derived T = T)
    (h : IdealIn U T) (a : ∀ X ∈ U, ∀ Y ∈ U, br X Y = 0) : U = ⊥ := by
  apply bot_unique
  intro X x
  have z : X ∈ centre T := (mem_centre c t).mpr ⟨h.le x,fun _ y => central_of_abelian t h a x y⟩
  exact Submodule.disjoint_def.mp (centre_disjoint t) _ z (p.ge (h.le x))

end QINilpotent.PaperII.DerivedSplit
