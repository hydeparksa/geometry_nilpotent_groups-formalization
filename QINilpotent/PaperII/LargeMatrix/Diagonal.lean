module

public import QINilpotent.PaperII.LargeMatrix.Skew

/-! The derived algebra acts on the middle summand by brackets and on the last by evaluation. -/
@[expose] public section
namespace QINilpotent.PaperII.LargeMatrix
open Module Set
open Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule
open SymbolLoss
open Images
open Spherical
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Z J J' : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w z : V} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {t s a b : ℝ}
variable (c : ClosedGroup M) (p : PolarGroup M) (g : Reversal M J)

noncomputable def act (h : X ∈ derived (alg M)) : End ℝ (Part M) :=
  ((br X).comp (derived (alg M)).subtype).codRestrict _
    (fun Y => (closed_alg c).ideal.closed h Y.property)

theorem act_val (h : X ∈ derived (alg M)) (Z : Part M) :
    (act c h Z).val = br X Z.val := rfl

noncomputable def diagonal (h : X ∈ derived (alg M)) : End ℝ (S M) :=
  (0 : End ℝ ℝ).prodMap ((act c h).prodMap X.toLinearMap)

theorem diagonal_apply (h : X ∈ derived (alg M)) (u : S M) :
    diagonal c h u = (0,act c h u.2.1,X u.2.2) := rfl

include g in
theorem diag_skew (a : ℝ) (h : X ∈ derived (alg M)) :
    diagonal c h ∈ skewAdjointLieSubalgebra (wide M J a) := by
  apply (mem _).mpr
  intro u w
  rw [wide_apply,wide_apply,diagonal_apply,diagonal_apply]
  simp only [act_val,g.invariant h]
  rw [br_skew X u.2.1.val,neg_mul (br u.2.1.val X),map_neg,tr_br]
  ring

noncomputable def diag (a : ℝ) (h : X ∈ derived (alg M)) : W M J a :=
  ⟨diagonal c h,diag_skew c g a h⟩

theorem diag_apply (a : ℝ) (h : X ∈ derived (alg M)) (u : S M) :
    (diag c g a h).val u = (0,act c h u.2.1,X u.2.2) := rfl

theorem natural (a : ℝ) (h : X ∈ derived (alg M)) (v : V) :
    ⁅diag c g a h,turn c p g a v⁆ = turn c p g a (X v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  rw [lie_apply,turn_apply,turn_apply,diag_apply,diag_apply,turn_apply]
  apply coords
  · simp [g.invariant h]
  · simp [act_val,lower_val,g.r_action c p h]
  simp [act_val,br_eq,mul_apply_eq_comp]
  abel

end QINilpotent.PaperII.LargeMatrix
