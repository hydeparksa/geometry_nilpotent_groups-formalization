module

public import QINilpotent.PaperI.CutRoot.Gap
public import Mathlib.GroupTheory.Nilpotent

/-! Orthogonal actions and their closed invariant subspaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology
open scoped RealInnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Action (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  T : G →* (E →L[ℝ] E)
  iso : ∀ (g : G) (x y : E), ⟪T g x, T g y⟫ = ⟪x,y⟫

namespace Action
variable (S : Action G E)

@[simp] theorem one (x : E) : S.T 1 x = x := by rw [map_one]; rfl

theorem mul (g h : G) (x : E) : S.T (g*h) x = S.T g (S.T h x) := by
  rw [map_mul]
  rfl

@[simp] theorem inv_apply (g : G) (x : E) : S.T g⁻¹ (S.T g x) = x := by
  rw [← S.mul, inv_mul_cancel, S.one]

@[simp] theorem apply_inv (g : G) (x : E) : S.T g (S.T g⁻¹ x) = x := by
  rw [← S.mul, mul_inv_cancel, S.one]

theorem adj (g : G) (x y : E) : ⟪x,S.T g y⟫ = ⟪S.T g⁻¹ x,y⟫ := by
  simpa only [S.apply_inv] using S.iso g (S.T g⁻¹ x) y

theorem norm (g : G) (x : E) : ‖S.T g x‖ = ‖x‖ := by
  have h := S.iso g x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end Action

structure Space (S : Action G E) where
  W : Submodule ℝ E
  closed : IsClosed (W : Set E)
  stable : ∀ g, ∀ x ∈ W, S.T g x ∈ W

namespace Space
variable {S : Action G E}

def whole (S : Action G E) : Space S where
  W := ⊤
  closed := isClosed_univ
  stable _ _ _ := Submodule.mem_top

def meet (M N : Space S) : Space S where
  W := M.W ⊓ N.W
  closed := M.closed.inter N.closed
  stable g x hx := ⟨M.stable g x hx.1, N.stable g x hx.2⟩

noncomputable def perp (M : Space S) : Space S where
  W := M.Wᗮ
  closed := M.W.isClosed_orthogonal
  stable g x hx := by
    refine (M.W.mem_orthogonal _).2 fun y hy => ?_
    rw [S.adj]
    exact (M.W.mem_orthogonal x).1 hx _ (M.stable _ y hy)

end Space

end QINilpotent.PaperI.Cuts
