module

public import QINilpotent.PaperII.LargeFixed.Span

/-! There are no fixed vectors in the derived algebra. A commuting skew endomorphism kills the extra line. -/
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

namespace Fixed
variable (f : Fixed c g K) (d : Large M Y μ α x J t)
include f d

omit f d in
theorem no_centre (c : ClosedGroup M) (p : PolarGroup M) (m : A ∈ derived (alg M))
    (h : ∀ X ∈ derived (alg M), br X A = 0) : A = 0 := by
  have t := closed_alg c
  have r := stable_alg c p
  have i := centre_disjoint r.derived_stable
  rw [perfect t r] at i
  apply Submodule.disjoint_def.mp i A _ m
  refine (mem_centre t.ideal.closed r.derived_stable).mpr ⟨m,fun X b => ?_⟩
  rw [br_skew,h X b,neg_zero]

theorem line (n : a ≠ 0) : K.val (1,0,0) = 0 := by
  refine coords ?_ ?_ (f.output d n _)
  · have e := skew K (1,0,0) (1,0,0)
    simp [wide_apply] at e
    change (K.val (1,0,0)).1 = 0
    linarith
  apply no_centre c d.polar (K.val (1,0,0)).2.1.property
  intro X h
  have e := f.commute h (1,0,0)
  rw [map_zero,map_zero,show ((0,0,0) : S M) = 0 from rfl,map_zero] at e
  exact congrArg (fun z : S M => z.2.1.val) e

theorem scalar_output (n : a ≠ 0) (u : S M) : (K.val u).1 = 0 := by
  have e := skew K u (1,0,0)
  rw [f.line d n] at e
  simpa [wide_apply] using e

end Fixed

end QINilpotent.PaperII.LargeMatrix
