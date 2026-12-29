module

public import QINilpotent.PaperI.EstimateMonic.Projection

/-! Eliminate a single row. The second application of the character
criterion uses exactly one equation per letter, namely the supplied
power or the homogeneous monic relation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {P : Set ι} {n : ℕ}
    {N : Submodule ℂ M} {f : κ → M} {S : Set (Row ι κ)}
    {a : ι → ℕ} {b : κ → ℕ} {d : ℕ} {r : Row ι κ}

theorem evaluate_substitution {τ : Type*} (X : ι → End ℂ M) (f : κ → M)
    (g : τ → Row ι κ) (R : Row ι τ) :
    evaluate X (fun j => evaluate X f (g j)) R =
      evaluate X f (evaluate prepend g R) := by
  induction R using row_induction with
  | zero => simp
  | add s t hs ht => rw [map_add,map_add,map_add,hs,ht]
  | mul z w j => rw [map_smul,map_smul,map_smul,evaluate_term,evaluate_term,evaluate_word]

theorem monic_transfer [Finite ι] [Finite κ] (ha : ∀ i, 0 < a i)
    (hom : Graded a b S) (test : Restricted P S)
    (hr : (grading a b).pure d r) (step : central X n) (stable : Stable X N)
    (h : ∀ R ∈ S, evaluate X f R ∈ N) (I : ι) :
    ∃ (m : ℕ) (R : Row ι Unit), Monic a P I m R ∧
      evaluate X (fun _ => evaluate X f r) R ∈ N := by
  obtain ⟨m,R,hR,eq⟩ := monic_relation n ha hom test hr I
  exact ⟨m,R,hR,by rw [evaluate_substitution]; exact absorbs step stable h eq⟩

/-- Select the scalar system for the one row that is to be controlled. -/
theorem scalar_system {x : M}
    (powers : ∀ j ∈ P, ∃ k : ℕ, (X j ^ k) x ∈ N)
    (relation : ∀ j ∉ P, ∃ (m : ℕ) (R : Row ι Unit),
      Monic a P j m R ∧ evaluate X (fun _ => x) R ∈ N) :
    ∃ R : ι → Row ι Unit, (∀ j, evaluate X (fun _ => x) (R j) ∈ N) ∧
      (∀ j ∈ P, ∃ k, R j = powerRow j k) ∧ (∀ j ∉ P, ∃ m, Monic a P j m (R j)) := by
  have choose_row (j : ι) : ∃ r : Row ι Unit, evaluate X (fun _ => x) r ∈ N ∧
      (j ∈ P → ∃ k, r = powerRow j k) ∧ (j ∉ P → ∃ m, Monic a P j m r) := by
    by_cases hj : j ∈ P
    · obtain ⟨k,hk⟩ := powers j hj
      exact ⟨powerRow j k,by rw [power_eval]; exact hk,fun _ => ⟨k,rfl⟩,fun h => (h hj).elim⟩
    · obtain ⟨m,R,hR,h⟩ := relation j hj
      exact ⟨R,h,fun k => (hj k).elim,fun _ => ⟨m,hR⟩⟩
  choose R h hk hm using choose_row
  exact ⟨R,h,hk,hm⟩

theorem scalar_symbols (ha : ∀ i, 0 < a i) {R : ι → Row ι Unit}
    (power : ∀ j ∈ P, ∃ k, R j = powerRow j k)
    (rel : ∀ j ∉ P, ∃ m, Monic a P j m (R j)) :
    injectiveSymbols (range R) := by
  intro χ hχ x hx
  by_contra hn
  have nz : x () ≠ 0 := fun h => hn (funext fun j => by cases j; exact h)
  have hz (j : ι) (hj : j ∈ P) : χ j = 0 := by
    obtain ⟨k,eq⟩ := power j hj
    have e := hx _ (mem_range_self j)
    rw [eq,power_symbol] at e
    by_contra h
    exact mul_ne_zero (pow_ne_zero _ h) nz e
  apply hχ
  funext j
  by_cases hj : j ∈ P
  · exact hz j hj
  obtain ⟨m,hm⟩ := rel j hj
  have e := hx _ (mem_range_self j)
  rw [hm.symbol ha hz] at e
  by_contra h
  exact mul_ne_zero (pow_ne_zero _ h) nz e

theorem scalar_elimination [Finite ι] (ha : ∀ i, 0 < a i)
    (step : central X n) (stable : Stable X N) (sat : Saturated X N) {x : M}
    (powers : ∀ j ∈ P, ∃ k : ℕ, (X j ^ k) x ∈ N)
    (relation : ∀ j ∉ P, ∃ (m : ℕ) (R : Row ι Unit),
      Monic a P j m R ∧ evaluate X (fun _ => x) R ∈ N) : x ∈ N := by
  obtain ⟨R,hR,hk,hm⟩ := scalar_system powers relation
  have hom : Graded a (fun _ => 0) (range R) := by
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ P
    · obtain ⟨k,eq⟩ := hk j hj
      rw [eq]
      exact ⟨_,power_pure _ _ _⟩
    · obtain ⟨m,h⟩ := hm j hj
      exact ⟨_,h.pure⟩
  apply character_criterion (u := fun _ => x) ha hom (scalar_symbols ha hk hm)
    step stable sat _ ()
  rintro _ ⟨j,rfl⟩
  exact hR j

theorem eliminate [Finite ι] [Finite κ] (ha : ∀ i, 0 < a i)
    (hom : Graded a b S) (test : Restricted P S)
    (hr : (grading a b).pure d r) (step : central X n)
    (stable : Stable X N) (sat : Saturated X N)
    (h : ∀ R ∈ S, evaluate X f R ∈ N)
    (powers : ∀ j ∈ P, ∃ k : ℕ, (X j ^ k) (evaluate X f r) ∈ N) :
    evaluate X f r ∈ N :=
  scalar_elimination ha step stable sat powers
    (fun j _ => monic_transfer ha hom test hr step stable h j)

end QINilpotent.PaperI.Estimates
