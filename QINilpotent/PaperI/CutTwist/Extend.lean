module

public import QINilpotent.PaperI.CutTwist.Closed

/-! The next equation is untwisted and closed by integration by parts on the earlier rows. -/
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

theorem ready (law : smoothLaw e) (h : Closed s S α) (v : V)
    (hp : ∀ a, Solves s M α p (s.s a v)) : Scalar.Closed S e (target s M α p v) := by
  intro a b u hu
  have hc := cut_closed (M := M) law h a b v hu
  have ha := ((hp a).2 b).skew (hu.hasD law b)
  have hb := ((hp b).2 a).skew (hu.hasD law a)
  simp only [target_apply, inner_add_left, inner_sub_left] at hc ha hb ⊢
  rw [s.lie a b v, map_add, inner_add_left] at hb
  linarith

theorem solve_next (law : smoothLaw e) (hM : Admissible e M) (h : Closed s S α) (v : V)
    (hp : ∀ a, Solves s M α p (s.s a v)) :
    ∃ x ∈ M.W, ∀ a, S.HasD e a x (target s M α p v a) := by
  obtain ⟨x,hx,he⟩ := hM.solve _ (ready law h v hp)
  refine ⟨x,hx,fun a => ?_⟩
  have hm : target s M α p v a ∈ M.W := M.W.add_mem (M.mem _) (hp a).1
  simpa only [M.eq hm] using he a

omit [CompleteSpace E] in
theorem row_extension {W : Submodule ℝ V} {v : V} (hv : v ∉ W)
    (x : E) (p : V →ₗ[ℝ] E) :
    ∃ q : V →ₗ[ℝ] E, q v = x ∧ ∀ w ∈ W, q w = p w := by
  have hn : W.mkQ v ≠ 0 := fun he => hv ((Submodule.Quotient.mk_eq_zero W).mp he)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let q := p + (LinearMap.toSpanSingleton ℝ E (x-p v)).comp (f.comp W.mkQ)
  have hh (w : V) : q w = p w + f (W.mkQ w) • (x-p v) := rfl
  refine ⟨q,?_,fun w hw => ?_⟩
  · rw [hh,hf,one_smul,add_sub_cancel]
  · rw [hh,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hw,
      map_zero,zero_smul,add_zero]

end Rows

end QINilpotent.PaperI.Cuts
