module

public import QINilpotent.PaperII.Strings.Reflection

/-! Reflections transport whole weight spaces. In particular
the root multiplicity is preserved even at non-simple roots. -/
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

noncomputable def mirror (α μ : T →ₗ[ℝ] ℝ) : T →ₗ[ℝ] ℝ :=
  μ - μ (coroot α) • α

theorem UnitLowering.twist (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (μ : T →ₗ[ℝ] ℝ) : (u.normalises c h).twist μ = mirror α μ := by
  let m := u.normalises c h
  ext H
  obtain ⟨H,rfl⟩ := m.onT.surjective H
  have e : m.onT H = H - α H • coroot α := Subtype.ext (u.conjugate c h H)
  rw [m.twist_onT,e,mirror,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_sub,
    map_smul,map_smul,coroot_value h]
  simp only [smul_eq_mul]
  ring

theorem UnitLowering.weights (u : UnitLowering G α X) (c : Chamber G D) (h : α ≠ 0)
    (μ : T →ₗ[ℝ] ℝ) :
    (hSpace T μ).map (weyl X).toLinearMap = hSpace T (mirror α μ) := by
  rw [(u.normalises c h).space,u.twist c h]

theorem root_map (m : Normalises G T A) (hg : ClosedGroup G) (β : T →ₗ[ℝ] ℝ) :
    (rootSpace G T β).map (rot A) = rootSpace G T (m.twist β) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨Z,h,rfl⟩
    exact m.root hg h
  intro Z h
  have e := m.adjoint.root hg h
  rw [m.cancel_twist] at e
  exact ⟨_,e,cancel_rot m.orthogonal _⟩

theorem root_dimension (m : Normalises G T A) (hg : ClosedGroup G) (β : T →ₗ[ℝ] ℝ) :
    finrank ℝ (rootSpace G T (m.twist β)) = finrank ℝ (rootSpace G T β) := by
  have e := root_map m.adjoint hg (m.twist β)
  rw [m.cancel_twist] at e
  apply le_antisymm
  · rw [← root_map m hg]
    exact Submodule.finrank_map_le _ _
  conv_lhs => rw [← e]
  exact Submodule.finrank_map_le _ _

theorem mirror_dim (c : Chamber G D) (h : α ∈ positive G D) (β : T →ₗ[ℝ] ℝ) :
    finrank ℝ (rootSpace G T (mirror α β)) = finrank ℝ (rootSpace G T β) := by
  obtain ⟨X,u⟩ := unit_exists h
  rw [← u.twist c (ne_of_positive h),root_dimension _ c.closed]

end QINilpotent.PaperII.Strings
