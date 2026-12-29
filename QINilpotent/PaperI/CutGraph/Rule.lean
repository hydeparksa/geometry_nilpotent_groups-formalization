module

public import QINilpotent.PaperI.CutGraph.Extend

/-! The weak product rule with one factor a cut primitive. No derivative of the individual velocity components is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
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
variable [FiniteDimensional ℝ L]

theorem Closed.test_graph (hS : S.Strong) (law : smoothLaw e) (h : Closed s S α)
    (a b : L) (v : V) {x : E} {d : L →ₗ[ℝ] E} (hx : S.Graph e x d) :
    ⟪α a v,d b⟫ - ⟪α b v,d a⟫ =
      ⟪α (e.ad a b) v + α b (s.s a v) - α a (s.s b v),x⟫ :=
  hx.two hS law _ _ _ _ _ (h a b v)

theorem product (hS : S.Strong) (law : smoothLaw e) (h : Closed s S α)
    (hp : ∀ v, Solves s M α p v) (a b : L) (u v : V) :
    ⟪p u,M.P (α (e.ad a b) v)⟫ + ⟪p u, M.P (α b (s.s a v))⟫ -
      ⟪p u, M.P (α a (s.s b v))⟫ =
      ⟪M.P (α a v),M.P (α b u)⟫ - ⟪M.P (α b v),M.P (α a u)⟫ +
      ⟪p (s.s b u),M.P (α a v)⟫ - ⟪p (s.s a u),M.P (α b v)⟫ := by
  have hh : S.Graph e (p u) (target s M α p u) := (hp u).2
  have he := hh.two hS law b a _ _ _ (fun x hx =>
    cut_closed (M := M) law h a b v hx)
  rw [target_apply,target_apply,inner_add_right,inner_add_right,
    inner_sub_left,inner_add_left,real_inner_comm (p u) _,real_inner_comm (p u) _,
    real_inner_comm (p u) _,real_inner_comm (p (s.s b u)) _,real_inner_comm (p (s.s a u)) _] at he
  linarith

end Rows

end QINilpotent.PaperI.Cuts
