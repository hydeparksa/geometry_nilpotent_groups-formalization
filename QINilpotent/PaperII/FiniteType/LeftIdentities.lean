module

public import QINilpotent.PaperII.FiniteType.Consequences

/-! Paper II §2, red:module. Left-consequence identities for any system
of weighted homogeneous equations with injective nonzero symbols. The
coefficients are chosen in the free module, before a solution is given. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι κ : Type*} {S : Set (Row ι κ)} {b : κ → ℕ} {m n : ℕ}

theorem word_quotient {M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {N : Submodule ℂ M} (h : Stable X N) (w : List ι) (x : M) :
    word h.quotient w (N.mkQ x) = N.mkQ (word X w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word_cons,word_cons,mul_apply_eq_comp,mul_apply_eq_comp,ih,h.on_mk]

/-- Words of length at least m are consequences modulo the universal
relations valid in every group of step at most n+1. -/
def bound (n m : ℕ) (S : Set (Row ι κ)) : Prop :=
  ∀ (w : List ι), m ≤ w.length → ∀ a : κ, term w a ∈ consequences (S ∪ laws n)

theorem left_identities [Finite ι] [Finite κ] (n : ℕ) (hom : homogeneous b S)
    (test : injectiveSymbols S) : ∃ m, bound n m S := by
  let N := consequences (S ∪ laws n)
  have kill : S ∪ laws n ⊆ (N : Set (Row ι κ)) := fun _ h => mem_consequences h
  have stable := consequences_stable (S ∪ laws n)
  have hx := Weights.raises_quotient (hom.laws_union n).graded stable (prepend_raises b)
  have step := stable.central_quotient n (fun _ h => kill (Or.inr h))
  have symb := test.quotient stable (fun _ h => kill (Or.inl h))
  obtain ⟨m,hm⟩ := finite_type n step (generated_rows.quotient stable) hx symb
  refine ⟨m,fun w hw a => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ (term w a) = 0
  have eq := word_quotient stable w (term [] a)
  rw [hm w hw,LinearMap.zero_apply,prefix_term,List.append_nil] at eq
  exact eq.symm

def rowsAt (b : κ → ℕ) (S : Set (Row ι κ)) (d : ℕ) : Set (Row ι κ) :=
  {z | ∃ w r k, r ∈ S ∧ (rowWeights b).pure k r ∧ w.length + k = d ∧ word prepend w r = z}

/-- The left multiples of the equations may be taken in exactly the
degree of the target word. The other summand is identically zero upon
evaluation in a Lie algebra of the prescribed step. -/
theorem bound.homogeneous_identity (h : bound n m S) (hom : homogeneous b S)
    (w : List ι) (hw : m ≤ w.length) (a : κ) :
    term w a ∈ Submodule.span ℂ (rowsAt b S (w.length + b a)) ⊔ consequences (laws n) := by
  let d := w.length + b a
  let U := Submodule.span ℂ (rowsAt b S d) ⊔ consequences (laws n)
  have sub : consequences (S ∪ laws n) ≤ U.comap ((rowWeights b).part d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,r,hr,rfl⟩
    obtain ⟨k,hk⟩ := hom.laws_union n r hr
    rw [SetLike.mem_coe,Submodule.mem_comap,(word_raises (prepend_raises b) v).pure hk d]
    split
    · rename_i eq
      rcases hr with hs|hl
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨v,r,k,hs,hk,eq.symm,rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v,r,hl,rfl⟩)
    · exact U.zero_mem
  have mem : (rowWeights b).part (w.length + b a) (term w a) ∈ U := sub (h w hw a)
  rwa [(pure_term b w a).at_degree] at mem

end QINilpotent.PaperII.FiniteType
