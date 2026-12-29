module

public import QINilpotent.PaperI.CutSpaces.Action

/-! Projection commutes with the action. Nested residuals split orthogonally. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Action G E}
variable [CompleteSpace E]
namespace Space
variable (M : Space S)

instance complete : CompleteSpace M.W := @IsClosed.completeSpace_coe _ _ _ _ M.closed

noncomputable def P : E →L[ℝ] E := M.W.starProjection

theorem mem (x : E) : M.P x ∈ M.W := M.W.starProjection_apply_mem x

theorem rest (x : E) : x - M.P x ∈ M.Wᗮ := M.W.sub_starProjection_mem_orthogonal x

theorem eq {x : E} (hx : x ∈ M.W) : M.P x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem kill {x : E} (hx : x ∈ M.Wᗮ) : M.P x = 0 :=
  M.W.starProjection_apply_eq_zero_iff.mpr hx

theorem symm (x y : E) : ⟪M.P x,y⟫ = ⟪x,M.P y⟫ :=
  M.W.starProjection_isSymmetric _ _

theorem comm (g : G) (x : E) : M.P (S.T g x) = S.T g (M.P x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (M.stable g _ (M.mem x))
  rw [← map_sub]
  exact M.perp.stable g _ (M.rest x)

theorem proj_perp (x : E) : M.perp.P x = x - M.P x := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (show x - M.P x ∈ M.perp.W from M.rest x)
  rw [sub_sub_cancel]
  exact M.W.le_orthogonal_orthogonal (M.mem x)

theorem proj_drop (N : Space S) (h : N.W ≤ M.W) (x : E) :
    (M.meet N.perp).P x = M.P x - N.P x := by
  have hn : N.P (M.P x) = N.P x := by
    have hh := N.kill (Submodule.orthogonal_le h (M.rest x))
    rwa [map_sub, sub_eq_zero, eq_comm] at hh
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨M.W.sub_mem (M.mem x) (h (N.mem x)), hn ▸ N.rest (M.P x)⟩
  · intro w hw
    have hh := (M.W.mem_orthogonal _).mp (M.rest x) w hw.1
    have hk := (N.W.mem_orthogonal _).mp hw.2 _ (N.mem x)
    rw [real_inner_comm] at hh
    rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left, hh, hk, add_zero]

end Space

end QINilpotent.PaperI.Cuts
