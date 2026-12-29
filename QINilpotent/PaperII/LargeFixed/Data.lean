module

public import QINilpotent.PaperII.LargeMatrix.Simple

/-! The fixed point condition on the three blocks of a commuting skew endomorphism. -/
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
variable {c : ClosedGroup M} {p : PolarGroup M} {g : Reversal M J} {K : W M J a}

def Fixed (c : ClosedGroup M) (g : Reversal M J) (K : W M J a) : Prop :=
  ∀ X, ∀ h : X ∈ derived (alg M), ⁅diag c g a h,K⁆ = 0

def insertV (M : Subgroup (V ≃ₗ[ℝ] V)) : V →ₗ[ℝ] S M :=
  (LinearMap.inr ℝ ℝ _).comp (LinearMap.inr ℝ (Part M) V)

theorem insertV_apply (v : V) : insertV M v = (0,0,v) := rfl

namespace Fixed
variable (f : Fixed c g K)
include f

theorem commute (h : X ∈ derived (alg M)) (u : S M) :
    (0,act c h (K.val u).2.1,X (K.val u).2.2) = K.val (0,act c h u.2.1,X u.2.2) := by
  apply sub_eq_zero.mp
  rw [← diag_apply c g a h,← diag_apply c g a h,← lie_apply,f X h]
  rfl

theorem vector (h : X ∈ derived (alg M)) (v : V) :
    (0,act c h (K.val (insertV M v)).2.1,X (K.val (insertV M v)).2.2) =
      K.val (insertV M (X v)) := by
  simpa only [insertV_apply,map_zero] using f.commute h (insertV M v)

theorem middle (h : X ∈ derived (alg M)) (Z : Part M) :
    br X (K.val (0,Z,0)).2.1.val = (K.val (0,act c h Z,0)).2.1.val := by
  have e := f.commute h (0,Z,0)
  rw [map_zero] at e
  exact congrArg (fun z : S M => z.2.1.val) e

end Fixed

end QINilpotent.PaperII.LargeMatrix
