module

public import QINilpotent.PaperII.FiniteType.ContactBound
public import QINilpotent.PaperII.SymbolTestModule.Basis

/-! Finite type using every homogeneous relation on the columns. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolTest
open FiniteType

variable {V C M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommMonoid C] [Module ℝ C] [AddCommGroup M] [Module ℂ M]
    [Module ℝ M] [IsScalarTower ℝ ℂ M]
    {X : V →ₗ[ℝ] End ℂ M} {u : C →ₗ[ℝ] M}
    {ξ : V →ₗ[ℝ] ℂ} {w : C →ₗ[ℝ] ℂ}

variable {ι κ : Type*}

theorem component_pure (b : κ → ℕ) (n : ℕ) (r : Row ι κ) :
    (rowWeights b).pure n (component b n r) := by
  induction r using row_induction with
  | zero => rw [map_zero]; exact .zero _ _
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | mul c l j =>
    rw [map_smul,component_term]
    split
    · subst n
      exact (pure_term b l j).smul c
    · rw [smul_zero]
      exact .zero _ _

/-- All homogeneous relations amongst the chosen generators. -/
def system (Y : ι → End ℂ M) (a : κ → M) : Set (Row ι κ) :=
  {r | (∃ n, (rowWeights 0).pure n r) ∧ evaluate Y a r = 0}

theorem character_of_symbol (e : Basis ι ℝ V) (b : Basis κ ℝ C)
    {c : ι → ℂ} {a : κ → ℂ}
    (h : ∀ r ∈ system (fun i => X (e i)) (fun j => u (b j)), symbol c a r = 0) :
    Character X u (e.constr ℝ c) (b.constr ℝ a) := by
  intro n
  let f := (evaluate (fun i => X (e i)) (fun j => u (b j))).comp (component 0 n)
  let g := (symbol c a).comp (component 0 n)
  have incl : f.ker ≤ g.ker := fun r hr => h _ ⟨⟨n,component_pure _ _ r⟩,hr⟩
  obtain ⟨χ,t⟩ := factor incl
  refine ⟨χ,symbol_basis e b ?_⟩
  intro l hl j
  specialize t (term l j)
  simpa only [f,g,LinearMap.comp_apply,component_term,hl,Pi.zero_apply,add_zero,
    ite_true,evaluate_term,symbol_term,Function.comp_def,Basis.constr_basis] using t

theorem finite [FiniteDimensional ℝ V] [Module.Finite ℝ C]
    {n : ℕ} (h : central X n)
    (test : ∀ ξ : V →ₗ[ℝ] ℂ, ξ ≠ 0 → ∀ w, Character X u ξ w → w = 0) :
    ∃ m : ℕ, ∀ z, killed X m (u z) := by
  let _ : AddCommGroup C := Module.addCommMonoidToAddCommGroup ℝ
  let e := Module.finBasis ℝ V
  let b := Module.finBasis ℝ C
  let S := system (fun i => X (e i)) (fun j => u (b j))
  have sym : injectiveSymbols S := by
    intro c cn a r
    have ne : e.constr ℝ c ≠ 0 := by
      intro q
      apply cn
      funext i
      simpa using LinearMap.congr_fun q (e i)
    have z := test _ ne _ (character_of_symbol e b r)
    funext j
    simpa using LinearMap.congr_fun z (b j)
  obtain ⟨m,hm⟩ := left_identities n (b := 0) (S := S) (fun _ s => s.1) sym
  exact ⟨m,killed_basis e b (fun j l hl => hm.vanish (h.reindex e)
    (u := fun j => u (b j)) (fun _ s => s.2) l hl.ge j)⟩

end SymbolTest

end QINilpotent.PaperII
