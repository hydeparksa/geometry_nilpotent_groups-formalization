module

public import QINilpotent.PaperII.RowCriterion.Piece
public import QINilpotent.PaperII.Loss.Coordinates

/-! Use the actual top and target subspaces as the domain and codomain
of each row. This is the restriction map in red:triangular. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}

noncomputable def proj (d : Loss.System J T W) (w : W) : E →ₗ[ℝ] d.row w :=
  (d.row w).orthogonalProjectionOnto.toLinearMap

noncomputable def component (d : Loss.System J T W) (a : d.indices) :
    (E →L[ℝ] E) →ₗ[ℝ] (d.row 0 →ₗ[ℝ] d.row a.val) where
  toFun X := (proj d a.val).comp (X.toLinearMap.comp (d.row 0).subtype)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

noncomputable def parameter (d : Loss.System J T W) (a : d.indices) :
    d.part a.val →ₗ[ℝ] d.row 0 →ₗ[ℝ] d.row a.val :=
  (component d a).comp (d.part a.val).subtype

theorem parameter_apply (u : d.part a.val) (v : d.row 0) :
    (parameter d a u v).val = u.val v := by
  change (d.row a.val).starProjection (u.val v) = _
  exact Submodule.starProjection_eq_self_iff.mpr (d.first_row (d.part_le _ u.property) v.property)

theorem injective (d : Loss.System J T W) (a : d.indices) : Function.Injective (parameter d a) := by
  intro u v e
  apply Subtype.ext
  apply d.restrict_injective u.property v.property
  intro x m
  rw [← parameter_apply (a := a) u ⟨x,m⟩,← parameter_apply (a := a) v ⟨x,m⟩,e]

theorem row (d : Loss.System J T W) (a : d.indices) (v : d.Parameters) :
    component d a (d.graph v) =
      parameter d a (v a) + component d a (d.remainder a v) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [LinearMap.add_apply,Submodule.coe_add,parameter_apply]
  have t := DFunLike.congr_fun (d.triangular a v) x.val
  change (d.row a.val).starProjection (d.graph v x.val) =
    (v a).val ((d.row 0).starProjection x.val) + d.remainder a v x.val at t
  rw [Submodule.starProjection_eq_self_iff.mpr x.property] at t
  change _ = _ + (d.row a.val).starProjection (d.remainder a v x.val)
  have m : d.remainder a v x.val ∈ d.row a.val := (d.row a.val).starProjection_apply_mem _
  rw [Submodule.starProjection_eq_self_iff.mpr m]
  exact t

end QINilpotent.PaperII.RowCriterion
