module

public import QINilpotent.PaperII.LargeFixed.Vertex

/-! Propagation along the simple lowering words, followed by skewness on the paired lines. -/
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

theorem propagate : ∃ b : ℝ, ∀ v, K.val (insertV M v) = insertV M (b • v) := by
  obtain ⟨b,h⟩ := f.vertex d
  let P := (K.val.comp (insertV M) - (insertV M).comp (b • LinearMap.id)).ker
  have mem (v) : v ∈ P ↔ K.val (insertV M v) = insertV M (b • v) := sub_eq_zero
  have t : ∀ v, v ∈ P := by
    refine d.source.peak_spans P ((mem _).mpr h) ?_
    intro i v m
    apply (mem _).mpr
    change K.val (insertV M (i.val v)) = insertV M (b • i.val v)
    rw [← f.vector (d.low i.property) v,(mem v).mp m]
    simp [insertV_apply]
  exact ⟨b,fun v => (mem v).mp (t v)⟩

theorem kills (n : a ≠ 0) (v : V) : K.val (insertV M v) = 0 := by
  obtain ⟨b,h⟩ := f.propagate d
  have e := skew K (insertV M x) (insertV M (J x))
  rw [h,h] at e
  simp [wide_apply,insertV_apply,d.top_bottom] at e
  have b0 : b = 0 := (mul_eq_zero.mp (show a*b = 0 by linarith)).resolve_left n
  rw [h,b0,zero_smul,map_zero]

theorem output (n : a ≠ 0) (u : S M) : (K.val u).2.2 = 0 := by
  apply g.detect
  intro v
  have e := skew K u (insertV M v)
  rw [f.kills d n] at e
  simpa [wide_apply,insertV_apply,n] using e

end Fixed

end QINilpotent.PaperII.LargeMatrix
