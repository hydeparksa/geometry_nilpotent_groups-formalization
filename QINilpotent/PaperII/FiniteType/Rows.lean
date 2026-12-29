module

public import QINilpotent.PaperII.FiniteType.Module

/-! Paper II §2, red:module. A row is a finite linear combination of
words on unknowns. The free module of rows lets us keep the order of
the derivatives explicit and impose the Lie identities as relations. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

abbrev Row (ι κ : Type*) := (List ι × κ) →₀ ℂ

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A single word on one unknown. -/
noncomputable def term (w : List ι) (a : κ) : Row ι κ :=
  Finsupp.single (w,a) 1

theorem row_induction {P : Row ι κ → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ c : ℂ, ∀ w a, P (c • term w a)) (r : Row ι κ) : P r := by
  induction r using Finsupp.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | single wa c => simpa [term,Finsupp.smul_single] using mul c wa.1 wa.2

/-- Prepending the letter i models left multiplication by the field Xᵢ. -/
noncomputable def prepend (i : ι) : End ℂ (Row ι κ) :=
  Finsupp.linearCombination ℂ (fun t => term (i::t.1) t.2)

theorem prepend_term (i : ι) (w : List ι) (a : κ) :
    prepend i (term w a) = term (i::w) a := by
  unfold prepend term
  rw [Finsupp.linearCombination_single,one_smul]

theorem prefix_term (v w : List ι) (a : κ) :
    word prepend v (term w a) = term (v++w) a := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [word_cons,mul_apply_eq_comp,ih,prepend_term,List.cons_append]

theorem generated_rows [Finite κ] :
    generated (prepend (κ := κ) (ι := ι)) := by
  refine ⟨Set.range (term []),Set.finite_range _,?_⟩
  intro N inc hN
  have all (w : List ι) (a : κ) : term w a ∈ N := by
    induction w with
    | nil => exact inc ⟨a,rfl⟩
    | cons i w ih => rw [← prepend_term]; exact hN _ _ ih
  apply top_unique
  intro r _
  exact row_induction (P := fun x => x ∈ N) N.zero_mem (fun _ _ => N.add_mem)
    (fun c w a => N.smul_mem c (all w a)) r

/-- Evaluation in any space on which the horizontal fields act. -/
noncomputable def evaluate (X : ι → End ℂ M) (u : κ → M) : Row ι κ →ₗ[ℂ] M :=
  Finsupp.linearCombination ℂ (fun t => word X t.1 (u t.2))

theorem evaluate_term (X : ι → End ℂ M) (u : κ → M) (w : List ι) (a : κ) :
    evaluate X u (term w a) = word X w (u a) := by
  rw [evaluate,term,Finsupp.linearCombination_single,one_smul]

theorem evaluate_prepend (X : ι → End ℂ M) (u : κ → M) (i : ι) (r : Row ι κ) :
    evaluate X u (prepend i r) = X i (evaluate X u r) := by
  induction r using row_induction with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul c w a => rw [map_smul,map_smul,prepend_term,evaluate_term,map_smul,evaluate_term,
      map_smul,word_cons,mul_apply_eq_comp]

theorem evaluate_word (X : ι → End ℂ M) (u : κ → M) (v : List ι) (r : Row ι κ) :
    evaluate X u (word prepend v r) = word X v (evaluate X u r) := by
  induction v with
  | nil => rfl
  | cons i v ih =>
    rw [word_cons,word_cons,mul_apply_eq_comp,mul_apply_eq_comp,evaluate_prepend,ih]

theorem evaluate_nested (X : ι → End ℂ M) (u : κ → M) (n : ℕ)
    (v : Fin (n+1) → ι) (r : Row ι κ) :
    evaluate X u (nested prepend n v r) = nested X n v (evaluate X u r) := by
  induction n generalizing r with
  | zero => exact evaluate_prepend _ _ _ _
  | succ n ih =>
    simp only [nested,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,evaluate_prepend,ih]

noncomputable def scalars (c : ι → ℂ) (i : ι) : End ℂ ℂ := c i • (1 : End ℂ ℂ)

/-- Substitution of a scalar character for the horizontal fields. -/
noncomputable def symbol (c : ι → ℂ) (a : κ → ℂ) := evaluate (scalars c) a

theorem symbol_prepend (c : ι → ℂ) (a : κ → ℂ) (i : ι) (r : Row ι κ) :
    symbol c a (prepend i r) = c i * symbol c a r :=
  evaluate_prepend _ _ _ _

theorem symbol_term (c : ι → ℂ) (a : κ → ℂ) (w : List ι) (j : κ) :
    symbol c a (term w j) = (w.map c).prod * a j := by
  induction w with
  | nil =>
    rw [symbol,evaluate_term,List.map_nil,List.prod_nil,one_mul]
    rfl
  | cons i w ih =>
    rw [← prepend_term,symbol_prepend,ih,List.map_cons,List.prod_cons,mul_assoc]

/-- The character hypothesis quantifies over all nonzero complex
functionals in the chosen horizontal basis. -/
def injectiveSymbols (S : Set (Row ι κ)) : Prop :=
  ∀ c : ι → ℂ, c ≠ 0 → ∀ a : κ → ℂ, (∀ r ∈ S, symbol c a r = 0) → a = 0

end QINilpotent.PaperII.FiniteType
