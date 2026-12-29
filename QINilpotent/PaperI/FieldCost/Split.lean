module

public import QINilpotent.PaperI.FieldCost.Rows

/-! Projecting onto a subspace and estimating a bilinear form by a basis expansion. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : ℝ → Ω → U} {a b h : ℝ}
    {M N : Submodule ℝ U} {σ : ℝ → Ω → Ω}
variable [FiniteDimensional ℝ U] (B : U →ₗ[ℝ] Dual ℝ U) (P : Module.End ℝ U)
    (pm : ∀ u, P u ∈ M) (pr : ∀ u ∈ M, P u = u)
    (kill : ∀ u ∈ M, ∀ v ∈ N, B u v = 0)

omit [FiniteDimensional ℝ U] in
theorem choose_projection (M : Submodule ℝ U) :
    ∃ P : Module.End ℝ U, (∀ u, P u ∈ M) ∧ ∀ u ∈ M, P u = u := by
  obtain ⟨r,q⟩ := M.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr M.subtype_injective)
  refine ⟨M.subtype.comp r,fun u => (r u).property,fun u hu => ?_⟩
  let v : M := ⟨u,hu⟩
  exact congrArg M.subtype (show r (M.subtype v) = v from LinearMap.congr_fun q v)

include pr in
omit [FiniteDimensional ℝ U] in
theorem ModCost.remainder (hx : ModCost μ a M x) :
    RowCost μ a (fun r ω => x r ω - P (x r ω)) := by
  intro l _
  exact hx (l.comp (LinearMap.id - P)) (by
    intro u hu
    simp [pr u hu])

include pm kill in
theorem projected_pair (hx : RowCost μ a x) (hy : ModCost μ b N y) :
    FieldCost μ (a+b) (fun r ω => B (P (x r ω)) (y r ω)) := by
  let e := finBasis ℝ U
  have he (u v : U) : B (P u) v = ∑ i, e.coord i u * B (P (e i)) v := by
    conv => lhs; rw [← e.sum_repr u]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  conv => arg 3; ext r ω; rw [he]
  refine FieldCost.sum _ fun i _ => ?_
  exact (hx.row (e.coord i)).mul (hy (B (P (e i))) (kill _ (pm _)))

theorem RowCost.pair (hx : RowCost μ a x) (hy : RowCost μ b y) :
    FieldCost μ (a+b) (fun r ω => B (x r ω) (y r ω)) :=
  projected_pair B LinearMap.id (M := ⊤) (fun _ => Submodule.mem_top)
    (by simp) hx hy

end QINilpotent.PaperI.Scaling
