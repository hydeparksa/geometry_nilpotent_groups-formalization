module

public import QINilpotent.PaperI.CutTwist.Engel
public import QINilpotent.PaperI.CutTwist.Constant

/-! Weak closedness on rows and the equation for the next scalar primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
variable [CompleteSpace E]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
namespace Rows
variable {s : Rows e V} {α : L →ₗ[ℝ] V →ₗ[ℝ] E} {M : Space S} {p : V →ₗ[ℝ] E}

def Closed (s : Rows e V) (S : Action G E) (α : L →ₗ[ℝ] V →ₗ[ℝ] E) : Prop :=
  ∀ a b v u, S.Smooth e u →
    ⟪α a v,S.D e b u⟫ - ⟪α b v,S.D e a u⟫ =
      ⟪α (e.ad a b) v + α b (s.s a v) - α a (s.s b v),u⟫

noncomputable def target (s : Rows e V) (M : Space S) (α : L →ₗ[ℝ] V →ₗ[ℝ] E)
    (p : V →ₗ[ℝ] E) (v : V) : L →ₗ[ℝ] E :=
  M.P.toLinearMap.comp (α.flip v) + p.comp (s.s.flip v)

theorem target_apply (v : V) (a : L) :
    target s M α p v a = M.P (α a v) + p (s.s a v) := rfl

def Solves (s : Rows e V) (M : Space S) (α : L →ₗ[ℝ] V →ₗ[ℝ] E)
    (p : V →ₗ[ℝ] E) (v : V) : Prop :=
  p v ∈ M.W ∧ ∀ a, S.HasD e a (p v) (target s M α p v a)

theorem cut_closed (law : smoothLaw e) (h : Closed s S α) (a b : L) (v : V) {u : E}
    (hu : S.Smooth e u) :
    ⟪M.P (α a v),S.D e b u⟫ - ⟪M.P (α b v),S.D e a u⟫ =
      ⟪M.P (α (e.ad a b) v) + M.P (α b (s.s a v)) - M.P (α a (s.s b v)),u⟫ := by
  have hh := h a b v (M.P u) (Action.smooth_proj hu M)
  rw [Action.d_proj law hu,Action.d_proj law hu,← M.symm,← M.symm,
    ← M.symm _ u,map_sub,map_add] at hh
  exact hh

end Rows

end QINilpotent.PaperI.Cuts
