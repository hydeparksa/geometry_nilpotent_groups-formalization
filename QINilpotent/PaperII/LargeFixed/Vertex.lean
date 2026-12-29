module

public import QINilpotent.PaperII.LargeFixed.Data

/-! A commuting skew endomorphism preserves the highest line. The scalar is detected on the last block. -/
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

theorem horizontal : ∃ b : ℝ, ∀ v, (K.val (insertV M v)).2.2 = b • v := by
  let L : V →L[ℝ] V :=
    ((LinearMap.snd ℝ (Part M) V).comp ((LinearMap.snd ℝ ℝ _).comp
      (K.val.comp (insertV M)))).toContinuousLinearMap
  have e : ∀ X ∈ derived (alg M), br X L = 0 := by
    intro X m
    rw [br_eq,sub_eq_zero]
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun z : S M => z.2.2) (f.vector m v)
  obtain ⟨b,h⟩ := d.scalar_commutant e
  exact ⟨b,fun v => DFunLike.congr_fun h v⟩

theorem vertex : ∃ b : ℝ, K.val (insertV M x) = insertV M (b • x) := by
  obtain ⟨b,h⟩ := f.horizontal d
  refine ⟨b,coords ?_ ?_ (h x)⟩
  · have e := congrArg Prod.fst (f.vector d.derived_coroot x)
    rw [d.top_weight,map_smul,map_smul,Prod.smul_fst,smul_eq_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left d.mark_positive.ne'
  have e := congrArg (fun z : S M => z.2.1.val) (f.vector d.derived_coroot x)
  rw [d.top_weight,map_smul,map_smul] at e
  exact d.outside_range ((closed_alg c).ideal.le (K.val (insertV M x)).2.1.property)
    (s := μ (coroot α)) e (by linarith [le_abs_self (μ (coroot α)),d.weight])

end Fixed

end QINilpotent.PaperII.LargeMatrix
