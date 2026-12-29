module

public import QINilpotent.PaperI.EstimateGrading.Rows

/-! The algebraic part of le:char. First descend to the quotient by the
rows and the nilpotence identities, then take homogeneous components
to recover the required formal consequences. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module PaperII


open PaperII.FiniteType

variable {ι κ : Type*} {a : ι → ℕ} {b : κ → ℕ} {S : Set (Row ι κ)}

theorem positive_prepend (ha : ∀ i, 0 < a i) (b : κ → ℕ) :
    Positive (grading a b) prepend := fun i => ⟨_,ha i,prepend_degree a b i⟩

theorem Graded.laws (h : Graded a b S) (ha : ∀ i, 0 < a i) (n : ℕ) :
    Graded a b (S ∪ FiniteType.laws n) := by
  rintro r (hr|⟨v,w,j,rfl⟩)
  · exact h r hr
  · obtain ⟨_,_,p⟩ := (positive_prepend ha b).brackets (n+1) v
    exact ⟨_,p.pure (term_pure a b w j)⟩

theorem Graded.translated (h : Graded a b S) : Graded a b (translates S) := by
  rintro _ ⟨w,r,hr,rfl⟩
  obtain ⟨_,p⟩ := h r hr
  exact ⟨_,(word_degree (prepend_degree a b) w).pure p⟩

theorem Graded.project (h : Graded a b S) (n : ℕ) :
    consequences S ≤ (Submodule.span ℂ {s ∈ translates S | (grading a b).pure n s}).comap
      ((grading a b).part n) := by
  apply Submodule.span_le.mpr
  intro s hs
  obtain ⟨d,hd⟩ := h.translated s hs
  rw [SetLike.mem_coe,Submodule.mem_comap,hd n]
  split
  · subst d
    exact Submodule.subset_span ⟨hs,hd⟩
  · exact Submodule.zero_mem _

theorem Graded.stable (h : Graded a b S) :
    Stable (grading a b).part (consequences S) := by
  intro n x hx
  exact Submodule.span_mono (show {s ∈ translates S | (grading a b).pure n s} ⊆ translates S
    from fun _ h => h.1) (h.project n hx)

/-- Every sufficiently long word is a homogeneous left consequence,
modulo the nilpotence identities, with no restriction on the coefficients
of the differential system other than the stated character test. -/
theorem identities [Finite ι] [Finite κ] (n : ℕ)
    (ha : ∀ i, 0 < a i) (hom : Graded a b S) (test : injectiveSymbols S) :
    ∃ m, bound n m S := by
  let N := consequences (S ∪ laws n)
  have kill : S ∪ laws n ⊆ (N : Set (Row ι κ)) := fun _ h => mem_consequences h
  have stable := consequences_stable (S ∪ laws n)
  have hx := (positive_prepend ha b).quotient (hom.laws ha n).stable stable
  have step := stable.central_quotient n (fun _ h => kill (Or.inr h))
  have symb := test.quotient stable (fun _ h => kill (Or.inl h))
  obtain ⟨m,hm⟩ := hx.bound n step (generated_rows.quotient stable) symb
  refine ⟨m,fun w hw j => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ (term w j) = 0
  have eq := word_quotient stable w (term [] j)
  rw [hm w hw,LinearMap.zero_apply,prefix_term,List.append_nil] at eq
  exact eq.symm

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {u : κ → M} {N : Submodule ℂ M} {n : ℕ}

/-- A stable space of errors absorbs all formal consequences. -/
theorem absorbs (step : central X n) (stable : Stable X N)
    (h : ∀ r ∈ S, evaluate X u r ∈ N) :
    consequences (S ∪ laws n) ≤ N.comap (evaluate X u) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,r,hr,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,evaluate_word]
  induction w with
  | nil =>
    rcases hr with h'|h'
    · exact h _ h'
    · rw [step.laws_zero u h',map_zero]
      exact N.zero_mem
  | cons i w ih => exact stable _ _ ih

/-- This property is the analytic input for le:char. -/
def Saturated (X : ι → End ℂ M) (N : Submodule ℂ M) : Prop :=
  ∀ y, (∀ i, X i y ∈ N) → y ∈ N

theorem Saturated.words (sat : Saturated X N) {m : ℕ} {y : M}
    (h : ∀ w : List ι, m ≤ w.length → word X w y ∈ N) : y ∈ N := by
  induction m generalizing y with
  | zero => exact h [] le_rfl
  | succ m ih =>
    apply sat
    intro i
    apply ih
    intro w hw
    have hh := h (w++[i]) (by simp; omega)
    rw [word_append,mul_apply_eq_comp] at hh
    exact hh

theorem character_criterion [Finite ι] [Finite κ] (ha : ∀ i, 0 < a i)
    (hom : Graded a b S) (test : injectiveSymbols S)
    (step : central X n) (stable : Stable X N) (sat : Saturated X N)
    (h : ∀ r ∈ S, evaluate X u r ∈ N) : ∀ j, u j ∈ N := by
  obtain ⟨m,hm⟩ := identities n ha hom test
  intro j
  apply sat.words (m := m)
  intro w hw
  rw [← evaluate_term]
  exact absorbs step stable h (hm w hw j)

end QINilpotent.PaperI.Estimates
