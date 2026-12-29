module

public import QINilpotent.PaperII.IndexedFace.Metric

/-! Read the rows of the enlarged matrix as coroot evaluations of the loss. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}
namespace Listing
variable (d : Listing M D μ ι)
variable [DecidableEq ι] [Fintype ι] {v w : Option ι → ℝ} {a : Option ι → ℤ}

open Serre.Symmetriser

omit [DecidableEq ι] in
noncomputable def combination (v : Option ι → ℝ) := ∑ j, v (some j) • d.root j

omit [DecidableEq ι] in
theorem combination_apply (v : Option ι → ℝ) (Z : T) :
    d.combination v Z = ∑ j, v (some j) * d.root j Z := by
  simp [combination,LinearMap.sum_apply]

omit [DecidableEq ι] in
theorem pair_combination (v : Option ι → ℝ) (ν : T →ₗ[ℝ] ℝ) :
    ν (sharp T (d.combination v)) = ∑ j, v (some j) * ν (sharp T (d.root j)) := by
  rw [sharp_symm,d.combination_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [sharp_symm]

theorem row_some (v : Option ι → ℝ) (j : ι) :
    row d.matrix v (some j) = d.combination v (coroot (d.root j)) -
      v none * μ (coroot (d.root j)) := by
  rw [row,Fintype.sum_option,d.first_column,neg_mul,mul_comm (μ _),d.combination_apply,
    sub_eq_neg_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [old_entry,mul_comm]

theorem row_none (v : Option ι → ℝ) :
    row d.matrix v none = 2 * v none - ∑ j, v (some j) * μ (coroot (d.root j)) := by
  rw [row,Fintype.sum_option,show d.matrix.entry none none = 2 by simp [Serre.Datum.entry],
    sub_eq_add_neg,← Finset.sum_neg_distrib]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [first_row,neg_mul,mul_comm]

theorem row_extra (v : Option ι → ℝ) :
    d.scale none * row d.matrix v none =
      2 * d.scale none * v none - μ (sharp T (d.combination v)) := by
  rw [d.row_none,mul_sub,Finset.mul_sum,d.pair_combination,mul_left_comm,← mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,scale,d.cost]

end Listing

end QINilpotent.PaperII.Higher
