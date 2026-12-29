module

public import QINilpotent.Common.RemoveCommon
public import QINilpotent.PaperII.Shared.Descent

/-! Paper II §2, red:minimal. On a stable space F the first and common
kernels of the restricted tensor coincide. Hence the same quotient as in
Paper I has zero first kernel here. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module

variable {V Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Z] [Module ℝ Z] (R : Triple V Z) (F : Submodule ℝ V)

def leafTensor : Triple F Z := R.pull F.subtype

theorem mem_leaf_first (v : F) :
    v ∈ (leafTensor R F).first ↔ v.val ∈ R.restricted F := by
  rw [Triple.mem_first]
  exact ⟨fun h => ⟨v.property,fun a ha b hb => h ⟨a,ha⟩ ⟨b,hb⟩⟩,
    fun h a b => h.2 a a.property b b.property⟩

theorem stable_kernels (stable : F ≤ R.comparison (R.restricted F)) :
    (leafTensor R F).common = (leafTensor R F).first := by
  refine le_antisymm (Triple.common_le_first _) ?_
  intro v hv x y
  exact stable x.property y v ((mem_leaf_first R F v).mp hv)

/-- In particular, the third layer of the quotient contains a nonzero
triple, and the horizontal dimension has strictly decreased. -/
theorem stable_quotient [FiniteDimensional ℝ V] (proper : F ≠ ⊤)
    (diff : R.restricted F ≠ F) (stable : F ≤ R.comparison (R.restricted F)) :
    let D := (leafTensor R F).common
    finrank ℝ (F ⧸ D) < finrank ℝ V ∧
    ∃ q : Triple (F ⧸ D) Z, q.first = ⊥ ∧
      (∀ a b c : F, q.T (D.mkQ a) (D.mkQ b) (D.mkQ c) = R.T a b c) ∧
      ∃ x y z, q.T x y z ≠ 0 := by
  intro D
  refine ⟨D.finrank_quotient_le.trans_lt (Submodule.finrank_lt proper),?_⟩
  obtain ⟨q,eval,_,first⟩ := (leafTensor R F).remove_common
  have hz : q.first = ⊥ := by
    apply bot_unique
    intro x hx
    obtain ⟨v,rfl⟩ := D.mkQ_surjective x
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    rw [show D = _ from stable_kernels R F stable]
    exact (first v).mp hx
  refine ⟨q,hz,eval,?_⟩
  by_contra! h
  apply diff
  refine le_antisymm (fun _ hx => hx.1) ?_
  intro a ha
  refine ⟨ha,fun b hb c hc => ?_⟩
  exact (eval ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩).symm.trans (h _ _ _)

end QINilpotent.PaperII
