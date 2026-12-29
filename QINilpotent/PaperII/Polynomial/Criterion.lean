module

public import QINilpotent.PaperII.Polynomial.Weighted

/-! Paper II §2, red:module. The character condition gives a common
word bound. For polynomial right hand sides of degree at most d the
solutions have degree at most cd+m, where m is the homogeneous word
bound and c bounds the step. The result holds on every connected open
set and even for the full algebraic test dual. -/
@[expose] public section
namespace QINilpotent.PaperII.FiniteType
open Module

variable {ι J M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : ι → End ℂ M} {n : ℕ} {u : M}

theorem killed.reindex (h : killed X n u) (f : J → ι) :
    killed (fun j => X (f j)) n u := by
  intro w hw
  have eq : word (fun j => X (f j)) w = word X (w.map f) := by
    clear hw
    induction w with
    | nil => rfl
    | cons j w ih => rw [word_cons,List.map_cons,word_cons,ih]
  rw [eq]
  exact h _ (by simpa using hw)

end QINilpotent.PaperII.FiniteType

namespace QINilpotent.PaperII.Weak
open FiniteType Module MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (H : Stratified e D i c)
    {ι κ : Type*} [Finite ι] [Finite κ]
    (v : Basis ι ℝ V) {b : κ → ℕ} {S : Set (Row ι κ)}

theorem finite_type (hom : homogeneous b S) (test : injectiveSymbols S) :
    ∃ m, bound c m S ∧ ∀ (ν : Measure L) [IsAddHaarMeasure ν]
      (Ω : Set G), IsOpen Ω → IsConnected Ω → ∀ (u : κ → Functional e Ω) (d : ℕ),
      let X := fun j => horizontal (stratifiedLaw H) Ω i (v j)
      (∀ r ∈ S, ∃ p, Poly (d+1) p ∧ Represents ν (evaluate X u r) p) →
      ∀ a, ∃ p, Poly (c*d+m+1) p ∧ Represents ν (u a) p := by
  obtain ⟨m,hm⟩ := left_identities c hom test
  refine ⟨m,hm,?_⟩
  intro ν hν Ω ho hc u d X rhs a
  have k : ∀ r ∈ S, killed X (c*d+1) (evaluate X u r) := by
    intro r hr
    obtain ⟨p,hp,h⟩ := rhs r hr
    exact (h.killed_horizontal H hp).reindex v
  have step : central X c := (central_horizontal (stratifiedLaw H) H.triangular Ω i).reindex v
  have kill := killed.of_basis (X := horizontal (stratifiedLaw H) Ω i) v
    (hm.inhomogeneous step k a)
  rw [Nat.add_right_comm] at kill
  exact polynomial_horizontal H ν ho hc kill

end QINilpotent.PaperII.Weak
