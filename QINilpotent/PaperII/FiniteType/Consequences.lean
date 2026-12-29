module

public import QINilpotent.PaperII.FiniteType.RowWeights

/-! Paper II §2, red:module. Left consequences and the universal
nilpotence relations. A step at most n+1 kills brackets of n+2 letters,
including those applied to derivatives of the unknowns. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ : Type*}

def laws (n : ℕ) : Set (Row ι κ) :=
  {r | ∃ (v : Fin (n+2) → ι) (w : List ι) (a : κ), nested prepend (n+1) v (term w a) = r}

def translates (S : Set (Row ι κ)) : Set (Row ι κ) :=
  {r | ∃ (w : List ι) (s : Row ι κ), s ∈ S ∧ word prepend w s = r}

noncomputable def consequences (S : Set (Row ι κ)) := Submodule.span ℂ (translates S)

variable {S : Set (Row ι κ)} {b : κ → ℕ} {r : Row ι κ}

theorem mem_consequences (h : r ∈ S) : r ∈ consequences S :=
  Submodule.subset_span ⟨[],r,h,rfl⟩

theorem consequences_stable (S : Set (Row ι κ)) : Stable prepend (consequences S) := by
  intro i
  suffices consequences S ≤ (consequences S).comap (prepend i) from fun _ hx => this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨w,s,hs,rfl⟩
  exact Submodule.subset_span ⟨i::w,s,hs,rfl⟩

theorem homogeneous.laws_union (h : homogeneous b S) (n : ℕ) :
    homogeneous b (S ∪ laws n) := by
  rintro r (hr|⟨v,w,a,rfl⟩)
  · exact h r hr
  · exact ⟨_,(nested_raises (prepend_raises b) (n+1) v).pure (pure_term b w a)⟩

theorem homogeneous.on_translates (h : homogeneous b S) : homogeneous b (translates S) := by
  rintro _ ⟨w,s,hs,rfl⟩
  obtain ⟨d,hd⟩ := h _ hs
  exact ⟨_,(word_raises (prepend_raises b) w).pure hd⟩

/-- Left consequences can be chosen homogeneous in the prescribed degree. -/
theorem homogeneous.project (h : homogeneous b S) (n : ℕ) :
    consequences S ≤ (Submodule.span ℂ {s ∈ translates S | (rowWeights b).pure n s}).comap
      ((rowWeights b).part n) := by
  apply Submodule.span_le.mpr
  intro s hs
  obtain ⟨d,hd⟩ := h.on_translates s hs
  rw [SetLike.mem_coe,Submodule.mem_comap,hd n]
  split
  · subst d
    exact Submodule.subset_span ⟨hs,hd⟩
  · exact Submodule.zero_mem _

theorem homogeneous.graded (h : homogeneous b S) :
    Stable (rowWeights b).part (consequences S) := by
  intro n x hx
  exact Submodule.span_mono (show {s ∈ translates S | (rowWeights b).pure n s} ⊆ translates S
    from fun _ h => h.1) (h.project n hx)

variable {N : Submodule ℂ (Row ι κ)}

theorem Stable.central_quotient (s : Stable prepend N) (n : ℕ) (kill : laws n ⊆ (N : Set (Row ι κ))) :
    central s.quotient n := by
  intro i v
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  rw [← nested_cons,nested_quotient]
  change N.mkQ _ = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  induction x using row_induction with
  | zero => rw [map_zero]; exact N.zero_mem
  | add x y hx hy => rw [map_add]; exact N.add_mem hx hy
  | mul c w a =>
    rw [map_smul]
    exact N.smul_mem c (kill ⟨_,w,a,rfl⟩)

theorem injectiveSymbols.quotient (h : injectiveSymbols S) (s : Stable prepend N)
    (kill : S ⊆ N) : onlyZero s.quotient := by
  intro c f ne eig
  by_cases hc : c = 0
  · exact fun i => by rw [hc]; rfl
  let a := fun j => f (N.mkQ (term [] j))
  have agree (x : Row ι κ) : f (N.mkQ x) = symbol c a x := by
    induction x using row_induction with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul z w j =>
      rw [map_smul,map_smul,map_smul]
      congr 1
      induction w with
      | nil =>
        rw [symbol_term,List.map_nil,List.prod_nil,one_mul]
      | cons i w ih =>
        rw [← prepend_term,← s.on_mk,eig,ih,symbol_prepend]
  have zero := h c hc a (by
    intro x hx
    have eq : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (kill hx)
    rw [← agree,eq,map_zero])
  exfalso
  apply ne
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  rw [agree,zero,LinearMap.zero_apply]
  induction x using row_induction with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | mul z w j => rw [map_smul,symbol_term,Pi.zero_apply,mul_zero,smul_zero]

end QINilpotent.PaperII.FiniteType
