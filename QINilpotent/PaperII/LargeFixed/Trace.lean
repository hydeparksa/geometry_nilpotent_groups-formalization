module

public import QINilpotent.PaperII.LargeFixed.Line

/-! On the derived summand, commutation makes the middle block symmetric on brackets for the trace pairing. -/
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

omit d in
theorem centroid (U Z : Part M) :
    br (K.val (0,U,0)).2.1.val Z.val = br U.val (K.val (0,Z,0)).2.1.val := by
  have e : act c Z.property U = -act c U.property Z := Subtype.ext (br_skew _ _)
  rw [br_skew,f.middle Z.property,f.middle U.property,e]
  rw [show ((0,-act c U.property Z,0) : S M) = -(0,act c U.property Z,0) by simp,map_neg]
  simp

theorem vanishes (n : a ≠ 0) (Y : Part M) : (K.val (0,Y,0)).2.1.val = 0 := by
  apply no_centre c d.polar (K.val (0,Y,0)).2.1.property
  intro X h
  apply (stable_alg c d.polar).derived_stable.separate
    ((closed_alg c).ideal.closed h (K.val (0,Y,0)).2.1.property)
  intro Z m
  have e := skew K (0,act c h Y,0) (0,⟨Z,m⟩,0)
  simp only [wide_apply,act_val,← f.middle h] at e
  have l := f.centroid Y ⟨Z,m⟩
  rw [tr_br X (K.val (0,Y,0)).2.1.val,l,← tr_br] at e
  simp at e
  rw [tr_br,l,← tr_br]
  apply (mul_eq_zero.mp _).resolve_left n
  linarith

theorem separate (n : a ≠ 0) : K = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨s,Z,v⟩
  change K.val (s,Z,v) = 0
  have h : K.val (0,Z,0) = 0 := coords (f.scalar_output d n _) (f.vanishes d n Z) (f.output d n _)
  rw [show ((s,Z,v) : S M) = s • (1,0,0) + (0,Z,0) + insertV M v by simp [insertV_apply],
    map_add,map_add,map_smul,f.line d n,h,f.kills d n,smul_zero,zero_add,zero_add]

end Fixed

end QINilpotent.PaperII.LargeMatrix
