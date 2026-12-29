module

public import QINilpotent.PaperI.CutTwist.Extend

/-! Extension over one more row, leaving all the previously solved equations unchanged. -/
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

structure Part (s : Rows e V) (M : Space S) (α : L →ₗ[ℝ] V →ₗ[ℝ] E)
    (W : Submodule ℝ V) (p : V →ₗ[ℝ] E) : Prop where
  stable : ∀ v ∈ W, ∀ a, s.s a v ∈ W
  solves : ∀ v ∈ W, Solves s M α p v

theorem Solves.linear {v w : V} (hv : Solves s M α p v) (hw : Solves s M α p w) (r : ℝ) :
    Solves s M α p (v + r • w) := by
  refine ⟨?_,fun a => ?_⟩
  · rw [map_add,map_smul]
    exact M.W.add_mem hv.1 (M.W.smul_mem r hw.1)
  · have hh := (hv.2 a).add ((hw.2 a).smul r)
    simp only [target_apply,map_add,map_smul,smul_add] at hh ⊢
    rw [add_add_add_comm]
    exact hh

theorem Solves.replace {v : V} (hv : Solves s M α p v) {q : V →ₗ[ℝ] E}
    (hv' : q v = p v) (hs : ∀ a, q (s.s a v) = p (s.s a v)) : Solves s M α q v := by
  refine ⟨hv'.symm ▸ hv.1,fun a => ?_⟩
  rw [target_apply,hv',hs]
  exact hv.2 a

theorem grow [FiniteDimensional ℝ L] (law : smoothLaw e) (hM : Admissible e M)
    (h : Closed s S α) {W : Submodule ℝ V} (hW : W ≠ ⊤) (hp : Part s M α W p) :
    ∃ U : Submodule ℝ V, W < U ∧ ∃ q, Part s M α U q := by
  obtain ⟨v,hv,hs⟩ := s.next law W hW
  obtain ⟨x,hx,he⟩ := solve_next law hM h v (fun a => hp.solves _ (hs a))
  obtain ⟨q,hq,hf⟩ := row_extension hv x p
  have hh : Solves s M α q v := by
    refine ⟨hq.symm ▸ hx,fun a => ?_⟩
    rw [target_apply,hq,hf _ (hs a)]
    exact he a
  refine ⟨W ⊔ ℝ ∙ v,lt_of_le_not_ge le_sup_left (fun hn => hv (hn
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))),q,?_,?_⟩
  · intro y hy a
    obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_add,map_smul]
    exact Submodule.mem_sup_left (W.add_mem (hp.stable w hw _) (W.smul_mem r (hs _)))
  · intro y hy
    obtain ⟨w,hw,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact ((hp.solves w hw).replace (hf w hw)
      (fun a => hf _ (hp.stable w hw a))).linear hh r

end Rows

end QINilpotent.PaperI.Cuts
