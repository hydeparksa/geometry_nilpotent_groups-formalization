module

public import QINilpotent.PaperII.FiniteType.LeftIdentities

/-! Paper II §2, red:module. Evaluate the universal identities in a
space of solutions. If the right hand sides are killed by all words of
length k, adding k to the homogeneous bound suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {u : κ → M} {S : Set (Row ι κ)} {n m k : ℕ}

theorem central.laws_zero (step : central X n) (u : κ → M) {r : Row ι κ}
    (h : r ∈ laws n) : evaluate X u r = 0 := by
  obtain ⟨v,w,a,rfl⟩ := h
  rw [evaluate_nested,nested,(step (v 0) (Fin.tail v)).eq,sub_self,LinearMap.zero_apply]

theorem consequences_vanish (step : central X n) (sol : ∀ r ∈ S, evaluate X u r = 0) :
    consequences (S ∪ laws n) ≤ (evaluate X u).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,r,hr,rfl⟩
  have eq : evaluate X u r = 0 := hr.elim (sol _) (step.laws_zero u)
  rw [SetLike.mem_coe,LinearMap.mem_ker,evaluate_word,eq,map_zero]

theorem bound.vanish (h : bound n m S) (step : central X n)
    (sol : ∀ r ∈ S, evaluate X u r = 0) (w : List ι) (hw : m ≤ w.length) (a : κ) :
    word X w (u a) = 0 := by
  rw [← evaluate_term]
  exact consequences_vanish step sol (h w hw a)

/-- This is the only assertion about polynomial right hand sides used
in the algebraic proof. It need only be verified for words of length k. -/
def killed (X : ι → End ℂ M) (k : ℕ) (f : M) : Prop :=
  ∀ v : List ι, v.length = k → word X v f = 0

theorem killed.longer {f : M} (h : killed X k f) (w : List ι) (hw : k ≤ w.length) :
    word X w f = 0 := by
  let d := w.length - k
  have len : (w.drop d).length = k := by rw [List.length_drop]; unfold d; omega
  rw [← List.take_append_drop d w,word_append,mul_apply_eq_comp,h _ len,map_zero]

theorem bound.inhomogeneous (h : bound n m S) (step : central X n)
    (rhs : ∀ r ∈ S, killed X k (evaluate X u r)) (a : κ) : killed X (k+m) (u a) := by
  intro w hw
  let v := w.take k
  let z := w.drop k
  have len : m ≤ z.length := by unfold z; rw [List.length_drop]; omega
  have small : k ≤ v.length := by unfold v; rw [List.length_take]; omega
  let f := (word X v).comp (evaluate X u)
  have incl : consequences (S ∪ laws n) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,r,hr,rfl⟩
    change word X v (evaluate X u (word prepend t r)) = 0
    rw [evaluate_word,← mul_apply_eq_comp,← word_append]
    rcases hr with hs|hl
    · exact (rhs r hs).longer _ (by rw [List.length_append]; omega)
    · rw [step.laws_zero u hl,map_zero]
  have eq : word X v (evaluate X u (term z a)) = 0 := incl (h z len a)
  rwa [evaluate_term,← mul_apply_eq_comp,← word_append,show v++z = w from List.take_append_drop _ _] at eq

theorem finite_type_rows [Finite ι] [Finite κ] {b : κ → ℕ} (n : ℕ)
    (hom : homogeneous b S) (test : injectiveSymbols S) :
    ∃ m, ∀ (X : ι → End ℂ M), central X n → ∀ (u : κ → M) (k : ℕ),
      (∀ r ∈ S, killed X k (evaluate X u r)) → ∀ a, killed X (k+m) (u a) := by
  obtain ⟨m,h⟩ := left_identities n hom test
  exact ⟨m,fun _ step _ _ rhs => h.inhomogeneous step rhs⟩

end QINilpotent.PaperII.FiniteType
