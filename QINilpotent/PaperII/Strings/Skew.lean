module

public import QINilpotent.PaperII.Strings.Commutators

/-! The skew centraliser term in the polarised commutator. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}

noncomputable def rotation (α : T →ₗ[ℝ] ℝ) (X Y : V →L[ℝ] V) :=
  br (X†) Y - dot α X Y • (coroot α).val

theorem polarise (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) :
    br (X†) Y + br (Y†) X = dot α X Y • (coroot α).val + dot α Y X • (coroot α).val := by
  have e := commutator c h ((rootSpace G T (-α)).add_mem a b)
  simp only [map_add,LinearMap.add_apply,commutator c h a,commutator c h b,add_smul] at e
  rw [add_assoc,add_assoc,add_right_inj,← add_assoc,← add_assoc,add_left_inj] at e
  rw [add_comm,add_comm (dot α X Y • _)]
  exact e

theorem skew (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) :
    rotation α X Y = -rotation α Y X := by
  rw [rotation,rotation,eq_neg_iff_add_eq_zero,sub_add_sub_comm,sub_eq_zero,polarise c h a b]

theorem skew_adj (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) : (rotation α X Y)† = -rotation α X Y := by
  rw [← skew c h b a]
  unfold rotation
  rw [map_sub,br_adj,ContinuousLinearMap.adjoint_adjoint,adj_smul,c.torus.sym (coroot α).property,
    dot_symm]

theorem neutral (c : Chamber G D) (h : α ≠ 0) (a : X ∈ rootSpace G T (-α))
    (b : Y ∈ rootSpace G T (-α)) : rotation α X Y ∈ skewCentraliser G T := by
  have m := root_bracket c.closed (c.torus.adj_root c.closed c.polar a) b
  rw [neg_add_cancel] at m
  have r : rotation α X Y ∈ rootSpace G T 0 :=
    Submodule.sub_mem _ m (Submodule.smul_mem _ _ (c.torus.neutral (coroot α).property))
  exact ⟨r,c.closed.skew_iff.mpr ⟨r.1,skew_adj c h a b⟩⟩

end QINilpotent.PaperII.Strings
