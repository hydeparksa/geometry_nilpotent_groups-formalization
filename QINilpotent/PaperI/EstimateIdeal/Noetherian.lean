module

public import QINilpotent.PaperI.EstimateIdeal.Brackets

/-! Right-nested brackets raise the filtration of the distinguished
ideal. The preceding elementary chain argument therefore applies to
this ideal, without needing ordered monomials to be independent. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set PaperII


open PaperII.FiniteType

variable {ι κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {P : Set ι} {n : ℕ}
    {T : End ℂ M}

theorem deeper_raise (j : ι) (h : T ∈ deeper X P n) :
    X j*T-T*X j ∈ deeper X P (n+1) := by
  obtain ⟨w,i,hi,hw,rfl⟩ := h
  exact ⟨j::w,i,hi,Nat.succ_le_succ hw,rfl⟩

theorem span_preserved (j : ι) (h : T ∈ Submodule.span ℂ (deeper X P n)) :
    X j*T-T*X j ∈ Submodule.span ℂ (deeper X P n) := by
  induction h using Submodule.span_induction with
  | mem t ht =>
    apply Submodule.subset_span
    rw [split_deeper X P n]
    exact Or.inr (deeper_raise _ ht)
  | zero =>
    rw [mul_zero,zero_mul,sub_self]
    exact Submodule.zero_mem _
  | add s t _ _ p q =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact Submodule.add_mem _ p q
  | smul a t _ p =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
    exact Submodule.smul_mem _ _ p

theorem bracket_raise (w : List ι) (j : ι) (h : T ∈ deeper X P n) :
    bracketWord X w j*T - T*bracketWord X w j ∈ Submodule.span ℂ (deeper X P (n+1)) := by
  induction w generalizing T with
  | nil => exact Submodule.subset_span (deeper_raise j h)
  | cons i w ih =>
    have a := span_preserved i (ih h)
    have b := ih (T := X i*T-T*X i) (by
      rw [split_deeper]
      exact Or.inr (deeper_raise i h))
    rw [bracketWord]
    convert Submodule.sub_mem _ a b using 1
    noncomm_ring

theorem chain_step [Finite ι] (h : Chain.Acc (deeper X P (n+1))) :
    Chain.Acc (deeper X P n) := by
  rw [split_deeper]
  apply h.layer (finite_layer _ _ _)
  intro Z hZ T hT
  rw [← split_deeper] at hT
  obtain ⟨w,j,_,_,rfl⟩ := hT
  apply bracket_raise
  rw [split_deeper]
  exact Or.inl hZ

/-- Left Noetherianity in the precise form used in le:monic. -/
theorem ideal_chain [Finite ι] (step : central X n) (P : Set ι) :
    Chain.Acc (range (marked X P)) := by
  have above : Chain.Acc (deeper X P (n+1)) := by
    apply Chain.Acc.zero
    rintro _ ⟨w,j,_,h,rfl⟩
    exact bracket_cutoff step w j h
  rw [marked_range]
  suffices h : ∀ k d : ℕ, d+k = n+1 → Chain.Acc (deeper X P d) from h (n+1) 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro d hd
    rw [Nat.add_zero] at hd
    exact hd.symm ▸ above
  | succ k ih =>
    intro d hd
    exact chain_step (ih (d+1) (by omega))

end QINilpotent.PaperI.Estimates
