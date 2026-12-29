module

public import QINilpotent.PaperII.IndexedFace.Coordinates

/-! The squared length depends only on the ordinary degree and the loss. -/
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

theorem row_old (v : Option ι → ℝ) (j : ι) :
    d.scale (some j) * row d.matrix v (some j) =
      (d.combination v - v none • μ) (sharp T (d.root j)) := by
  rw [row_some,scale,evaluate (d.ne j) (d.combination v - v none • μ),
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]

theorem formula (v : Option ι → ℝ) :
    d.symmetriser.form v v =
      d.combination v (sharp T (d.combination v)) -
        2 * v none * μ (sharp T (d.combination v)) + 2 * d.scale none * (v none)^2 := by
  rw [Serre.Symmetriser.form,Fintype.sum_option]
  simp only [symmetriser,d.row_old,d.row_extra]
  rw [← d.pair_combination,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq ι] in
noncomputable def loss (a : Option ι → ℤ) := d.combination (fun i => (a i : ℝ))

theorem length_formula (a : Option ι → ℤ) :
    d.symmetriser.sq a =
      d.loss a (sharp T (d.loss a)) -
        2 * (a none : ℝ) * μ (sharp T (d.loss a)) + 2 * d.scale none * (a none : ℝ)^2 :=
  d.formula _

omit [DecidableEq ι] in
theorem loss_mem (p : 0 ≤ a) : d.loss a ∈ AddSubmonoid.closure (Set.range d.root) := by
  refine AddSubmonoid.sum_mem _ (fun j _ => ?_)
  dsimp only
  rw [← Int.toNat_of_nonneg (show 0 ≤ a (some j) from p _),Int.cast_natCast,Nat.cast_smul_eq_nsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (show d.root j ∈ Set.range d.root from ⟨j,rfl⟩)) _

end Listing

end QINilpotent.PaperII.Higher
