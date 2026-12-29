module

public import QINilpotent.PaperI.CutTwist.Flag

/-! Twisted exactness on an arbitrary scalar cut. The twist need not be integrated to the group. -/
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

variable [FiniteDimensional ℝ L]

theorem unique (law : smoothLaw e) (hM : Admissible e M)
    {q : V →ₗ[ℝ] E} (hp : ∀ v, Solves s M α p v) (hq : ∀ v, Solves s M α q v) : p = q := by
  let W := LinearMap.ker (p - q)
  have he (v : V) : v ∈ W ↔ p v = q v := sub_eq_zero
  suffices hh : W = ⊤ from LinearMap.ext fun v => (he v).mp (by rw [hh]; trivial)
  by_contra ht
  obtain ⟨v,hv,hs⟩ := s.next law W ht
  apply hv
  apply (he v).mpr
  apply Action.free_unique hM.free (hp v).1 (hq v).1 _ (hp v).2
  intro a
  rw [target_apply,(he _).mp (hs a)]
  exact (hq v).2 a

theorem solve [FiniteDimensional ℝ V] (law : smoothLaw e) (hM : Admissible e M)
    (h : Closed s S α) : ∃! q : V →ₗ[ℝ] E, ∀ v, Solves s M α q v := by
  have hh (W : Submodule ℝ V) (hp : ∃ q, Part s M α W q) :
      ∃ q : V →ₗ[ℝ] E, ∀ v, Solves s M α q v := by
    induction W using WellFoundedGT.induction with
    | ind W ih =>
      obtain ⟨p,hp⟩ := hp
      by_cases hw : W = ⊤
      · exact ⟨p,fun v => hp.solves v (by rw [hw]; trivial)⟩
      obtain ⟨U,hu,hq⟩ := grow law hM h hw hp
      exact ih U hu hq
  have init : Part s M α ⊥ 0 := by
    constructor
    · simp
    · intro v hv
      rw [Submodule.mem_bot] at hv
      subst v
      refine ⟨M.W.zero_mem,fun a => ?_⟩
      simp only [target_apply,map_zero,zero_add]
      exact Action.HasD.zero _
  obtain ⟨q,hq⟩ := hh _ ⟨_,init⟩
  exact ⟨q,hq,fun r hr => unique law hM hr hq⟩

end Rows

end QINilpotent.PaperI.Cuts
