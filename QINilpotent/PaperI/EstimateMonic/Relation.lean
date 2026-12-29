module

public import QINilpotent.PaperI.EstimateIdeal.Generation

/-! A relation monic in I has all lower coefficients in the algebra of
the distinguished Lie ideal. A coefficient is recorded as a linear
combination of products of marked brackets of the prescribed degree. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {P : Set ι} {n : ℕ}
    {a : ι → ℕ} {I : ι} {m : ℕ} {r : Row ι Unit}

noncomputable def powerRow (I : ι) (m : ℕ) : Row ι Unit := term (List.replicate m I) ()

theorem power_eval (X : ι → End ℂ M) (x : M) (I : ι) (m : ℕ) :
    evaluate X (fun _ => x) (powerRow I m) = (X I ^ m) x := by
  rw [powerRow,evaluate_term]
  simp [word,List.prod_replicate]

theorem power_symbol (χ : ι → ℂ) (f : Unit → ℂ) (I : ι) (m : ℕ) :
    symbol χ f (powerRow I m) = χ I ^ m * f () := by
  rw [powerRow,symbol_term]
  simp [List.prod_replicate]

theorem power_pure (a : ι → ℕ) (I : ι) (m : ℕ) :
    (grading a (fun _ => 0)).pure (m*a I) (powerRow I m) := by
  simpa only [degree_replicate,add_zero] using!
    term_pure a (fun _ => 0) (List.replicate m I) ()

def lowerTerms (a : ι → ℕ) (P : Set ι) (I : ι) (m : ℕ) : Set (Row ι Unit) :=
  {z | ∃ j < m, ∃ t : List (List ι × P), degree (markedDegree a) t = (m-j)*a I ∧
    word (marked prepend P) t (powerRow I j) = z}

/-- The operator form of eq:monic, with a single unknown. -/
def Monic (a : ι → ℕ) (P : Set ι) (I : ι) (m : ℕ) (r : Row ι Unit) : Prop :=
  0 < m ∧ powerRow I m - r ∈ Submodule.span ℂ (lowerTerms a P I m)

theorem pure_of_span {d : ℕ} {p : Weights M} {S : Set M} {x : M}
    (h : ∀ y ∈ S, p.pure d y) (hx : x ∈ Submodule.span ℂ S) : p.pure d x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact .zero _ _
  | add y z _ _ k l => exact k.add l
  | smul a y _ k => exact k.smul a

theorem lower_pure (h : r ∈ lowerTerms a P I m) :
    (grading a (fun _ => 0)).pure (m*a I) r := by
  obtain ⟨j,hj,t,ht,rfl⟩ := h
  have hh := (word_degree (marked_degree (prepend_degree a (fun _ : Unit => 0)) P) t).pure
    (power_pure a I j)
  rwa [ht,← add_mul,Nat.sub_add_cancel hj.le] at hh

theorem Monic.pure (h : Monic a P I m r) :
    (grading a (fun _ => 0)).pure (m*a I) r := by
  have sub := pure_of_span (fun _ hr => lower_pure hr) h.2
  simpa only [sub_sub_cancel] using (power_pure a I m).sub sub

theorem marked_vanish {χ : ι → ℂ} (hz : ∀ j ∈ P, χ j = 0)
    (t : List ι × P) : marked (scalars χ) P t = 0 := by
  obtain ⟨w,j⟩ := t
  change bracketWord (scalars χ) w j = 0
  induction w with
  | nil => rw [bracketWord,scalars,hz _ j.property,zero_smul]
  | cons i w ih => rw [bracketWord,ih,mul_zero,zero_mul,sub_self]

theorem lower_symbol (ha : ∀ i, 0 < a i) {χ : ι → ℂ}
    (hz : ∀ j ∈ P, χ j = 0) (f : Unit → ℂ) (h : r ∈ lowerTerms a P I m) :
    symbol χ f r = 0 := by
  obtain ⟨j,hj,t,ht,rfl⟩ := h
  cases t with
  | nil =>
    have pos := Nat.mul_pos (Nat.sub_pos_of_lt hj) (ha I)
    exact (pos.ne' ht.symm).elim
  | cons i w =>
    rw [symbol,marked_word_eval,word_cons,marked_vanish hz,mul_apply_eq_comp,LinearMap.zero_apply]

theorem Monic.symbol (h : Monic a P I m r) (ha : ∀ i, 0 < a i) {χ : ι → ℂ}
    (hz : ∀ j ∈ P, χ j = 0) (f : Unit → ℂ) :
    FiniteType.symbol χ f r = χ I ^ m * f () := by
  have inc : Submodule.span ℂ (lowerTerms a P I m) ≤ (FiniteType.symbol χ f).ker :=
    Submodule.span_le.mpr fun _ hr => lower_symbol ha hz f hr
  have z := LinearMap.mem_ker.mp (inc h.2)
  rw [map_sub,sub_eq_zero,power_symbol] at z
  exact z.symm

end QINilpotent.PaperI.Estimates
