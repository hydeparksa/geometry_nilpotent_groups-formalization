module

public import QINilpotent.PaperII.Polynomial.Criterion

/-! Paper II, red:module. Integer degrees on the unknowns may be shifted together to natural degrees. The shift leaves the equations, symbols and conclusions unchanged. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Weak FiniteType

variable {ι κ : Type*} [Finite κ] {b : κ → ℤ} {S : Set (Row ι κ)}

def IntegerHomogeneous (b : κ → ℤ) (S : Set (Row ι κ)) : Prop :=
  ∀ r ∈ S, ∃ d : ℤ, ∀ w a, r (w,a) ≠ 0 → (w.length : ℤ) + b a = d

theorem IntegerHomogeneous.shift (h : IntegerHomogeneous b S) :
    ∃ B : κ → ℕ, homogeneous B S := by
  obtain ⟨k,l⟩ := (Set.finite_range b).bddBelow
  let B (i : κ) := (b i - k).toNat
  refine ⟨B,fun r m => ?_⟩
  obtain ⟨d,a⟩ := h r m
  refine ⟨(d-k).toNat,?_⟩
  have t (s : Finset (List ι × κ)) (p : s ⊆ r.support) :
      (rowWeights B).pure (d-k).toNat (∑ i ∈ s, Finsupp.single i (r i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Weights.pure.zero _ _
    | @insert i s n ih =>
      rw [Finset.sum_insert n]
      refine Weights.pure.add ?_ (ih ((Finset.subset_insert _ _).trans p))
      have d' := a i.1 i.2 (Finsupp.mem_support_iff.mp (p (Finset.mem_insert_self _ _)))
      have lb : k ≤ b i.2 := l (Set.mem_range_self _)
      have deg : i.1.length + B i.2 = (d-k).toNat := by unfold B; omega
      have u := (pure_term B i.1 i.2).smul (r i)
      simpa only [term,Finsupp.smul_single,smul_eq_mul,mul_one,deg] using u
  rw [← Finsupp.sum_single r]
  exact t r.support (Finset.Subset.refl _)

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (H : Stratified e D i c)
    [Finite ι] (v : Basis ι ℝ V)

theorem integer_finite_type (hom : IntegerHomogeneous b S) (test : injectiveSymbols S) :
    ∃ m, bound c m S ∧ ∀ (ν : Measure L) [IsAddHaarMeasure ν]
      (Ω : Set G), IsOpen Ω → IsConnected Ω → ∀ (u : κ → Functional e Ω) (d : ℕ),
      let X := fun j => horizontal (stratifiedLaw H) Ω i (v j)
      (∀ r ∈ S, ∃ p, Poly (d+1) p ∧ Represents ν (evaluate X u r) p) →
      ∀ a, ∃ p, Poly (c*d+m+1) p ∧ Represents ν (u a) p := by
  obtain ⟨_,m⟩ := hom.shift
  exact Weak.finite_type H v m test

end QINilpotent.PaperII.Audit
