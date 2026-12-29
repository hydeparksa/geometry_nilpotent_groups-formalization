module

public import QINilpotent.PaperI.EstimateIdeal.Restriction

/-! Positive weights allow a homogeneous lifting of generators from the
quotient by the distinguished ideal. We keep the degrees of the
individual brackets, since the monic relation uses them. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {P : Set ι} {n : ℕ}
    {p : Weights M} {a : ι → ℕ} {u : M} {d : ℕ}

def markedDegree (a : ι → ℕ) {P : Set ι} (t : List ι × P) : ℕ :=
  degree a t.1 + a t.2

theorem marked_pos (ha : ∀ i, 0 < a i) (t : List ι × P) : 0 < markedDegree a t :=
  Nat.add_pos_right _ (ha t.2)

theorem bracket_degree (h : ∀ i, p.raises (a i) (X i)) (w : List ι) (j : ι) :
    p.raises (degree a w + a j) (bracketWord X w j) := by
  induction w with
  | nil => rw [degree_nil,zero_add]; exact h j
  | cons i w ih =>
    rw [degree_cons,add_assoc]
    exact (h i).bracket ih

theorem marked_degree (h : ∀ i, p.raises (a i) (X i)) (P : Set ι) (t : List ι × P) :
    p.raises (markedDegree a t) (marked X P t) := bracket_degree h _ _

theorem positive_marked (ha : ∀ i, 0 < a i) (h : ∀ i, p.raises (a i) (X i)) (P : Set ι) :
    Positive p (marked X P) := fun t => ⟨_,marked_pos ha t,marked_degree h _ t⟩

theorem generates_ideal [Finite ι] (ha : ∀ i, 0 < a i) (h : ∀ i, p.raises (a i) (X i))
    (step : central X n) (gen : generated X) (test : RestrictedEigen P X) :
    generated (marked X P) := by
  have stable := marked_stable X P
  have hy := positive_marked ha h P
  have pos : Positive p X := fun j => ⟨_,ha j,h j⟩
  have := (pos.quotient hy.gradedImages stable).finite n (through_quotient stable step)
    (gen.quotient stable) test.quotient
  exact hy.generate

theorem raises_power {T : End ℂ M} (h : p.raises d T) (k : ℕ) :
    p.raises (k*d) (T^k) := by
  induction k with
  | zero =>
    rw [zero_mul,pow_zero]
    intro n x
    simp
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.mul h

theorem word_in_range {α : Type*} (Y : α → End ℂ M) (w : List (range Y)) :
    ∃ t : List α, word Subtype.val w = word Y t := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons j w ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨i,hi⟩ := j.property
    exact ⟨i::t,by rw [word_cons,word_cons,ht,hi]⟩

theorem marked_eval (X : ι → End ℂ M) (w : List ι) (j : ι)
    (f : κ → M) (r : Row ι κ) :
    evaluate X f (bracketWord prepend w j r) = bracketWord X w j (evaluate X f r) := by
  induction w generalizing r with
  | nil => exact evaluate_prepend X f j r
  | cons i w ih =>
    simp only [bracketWord,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,evaluate_prepend,ih]

theorem marked_word_eval (X : ι → End ℂ M) (P : Set ι) (t : List (List ι × P))
    (f : κ → M) (r : Row ι κ) :
    evaluate X f (word (marked prepend P) t r) =
      word (marked X P) t (evaluate X f r) := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    rw [word_cons,mul_apply_eq_comp,word_cons,mul_apply_eq_comp]
    exact (marked_eval X _ _ f _).trans (congrArg _ ih)

end QINilpotent.PaperI.Estimates
