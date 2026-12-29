module

public import QINilpotent.PaperII.FaceBound.Dual

/-! Insert half a full loss at the old vertices and one at the new vertex. The extra row then has value one. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Serre.Symmetriser

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {S J I : Set (T →ₗ[ℝ] ℝ)}
    {E F : Submodule ℝ V} {H : T} {r : ℝ}
    {b : ℕ}
    {ι κ : Type*} {j l k₀ : ι}

structure Trial (μ α : T →ₗ[ℝ] ℝ) (J : Set (T →ₗ[ℝ] ℝ)) (ξ : T →ₗ[ℝ] ℝ) : Prop where
  full : Wall.Full J ξ
  cost : μ (sharp T ξ) = 2 * factor α
  test : ∀ β ∈ J, 2 * μ (sharp T β) ≤ ξ (sharp T β)

namespace Listing
variable (d : Listing M D μ ι) [DecidableEq ι] [Fintype ι]
    (t : Trial μ (d.root d.first) (Set.range d.root) ξ)

omit [DecidableEq ι] [Fintype ι] in
noncomputable def profile (ξ : T →ₗ[ℝ] ℝ) : Option ι → ℝ
  | none => 1
  | some j => ξ (d.dual j) / 2

include t
omit [DecidableEq ι] in
theorem half : d.combination (d.profile ξ) = (2:ℝ)⁻¹ • ξ := by
  rw [combination]
  conv_rhs => rw [← d.expand t.full.mem,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [profile,smul_smul,div_eq_inv_mul]

theorem extra : row d.matrix (d.profile ξ) none = 1 := by
  apply mul_left_cancel₀ (d.scale_pos none).ne'
  rw [d.row_extra,d.half t,profile,map_smul,map_smul,smul_eq_mul,t.cost,scale]
  ring

theorem comparison : Comparison d.matrix none (d.profile ξ) where
  extra := rfl
  positive a := by
    cases a with
    | none => exact one_pos
    | some j => exact div_pos (d.dual_pos t.full j) two_pos
  rows a := by
    cases a with
    | none => rw [d.extra t]; exact zero_le_one
    | some j =>
      apply nonneg_of_mul_nonneg_right _ (d.scale_pos (some j))
      rw [d.row_old,d.half t,profile,one_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      linarith [t.test _ ⟨j,rfl⟩]

end Listing

end QINilpotent.PaperII.Higher
