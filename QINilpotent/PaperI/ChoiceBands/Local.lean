module

public import QINilpotent.PaperI.ChoiceBands.Forms

/-! The part of a scalar observation that depends on the cut is locally a sum of matrix coefficients. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {f g : Space S → ℝ}

def observations (e : ExpChart G L) (S : Action G E) : Submodule ℝ (Space S → ℝ) where
  carrier := { f | ∀ M : Space S, Admissible e M → ∃ g ∈ forms S, ∀ N : Space S,
    N.W ≤ M.W → f N = g N }
  zero_mem' := fun _ _ => ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg M hM
    obtain ⟨u,hu,eu⟩ := hf M hM
    obtain ⟨v,hv,ev⟩ := hg M hM
    exact ⟨u+v,Submodule.add_mem _ hu hv,fun N h => congrArg₂ (· + ·) (eu N h) (ev N h)⟩
  smul_mem' := by
    intro a f hf M hM
    obtain ⟨g,hg,eg⟩ := hf M hM
    exact ⟨a • g,Submodule.smul_mem _ _ hg,fun N h => congrArg (a • ·) (eg N h)⟩

variable (hf : f ∈ observations e S)
include hf

theorem local_form (hM : Admissible e M) :
    ∃ g ∈ forms S, ∀ N : Space S, N.W ≤ M.W → f N = g N := hf M hM

theorem observation_zero : f (empty S) = 0 := by
  obtain ⟨g,hg,he⟩ := local_form hf (empty_admissible (S := S))
  rw [he _ le_rfl]
  simpa only [Finset.sum_empty] using (form_sum hg (M := empty S) (s := (∅ : Finset ℕ))
    (R := fun _ => empty S) (by simp [empty_proj])).symm

theorem observation_add {R : Space S} (hR : Admissible e R)
    (le : M.W ≤ R.W) (le' : N.W ≤ R.W) (orth : M.W ≤ N.Wᗮ) :
    f (plus M N) = f M + f N := by
  obtain ⟨g,hg,he⟩ := local_form hf hR
  rw [he _ (plus_le orth le le'),he M le,he N le',form_plus hg orth]

theorem observation_limit {R : Space S} (hR : Admissible e R) {P : ℕ → Space S}
    (le : ∀ i, (P i).W ≤ R.W) (le' : M.W ≤ R.W)
    (lim : ∀ x, Tendsto (fun n => (P n).P x) atTop (𝓝 (M.P x))) :
    Tendsto (fun n => f (P n)) atTop (𝓝 (f M)) := by
  obtain ⟨g,hg,he⟩ := local_form hf hR
  simp_rw [fun i => he _ (le i),he _ le']
  exact form_limit hg lim

end QINilpotent.PaperI.Choices
