module

public import QINilpotent.PaperI.OrderedSymbol.Pair

/-! Coordinates, first derivatives of second readings and ordered
second derivatives of the third reading all give rows of the same
total degree. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open FiniteType ComplexPair Scaling

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α σ : Type*} {H : Stratified e δ i c} {v : Basis α ℝ V}
    {b : σ → ℕ} {u : σ → Family e μ} {χ : α → ℂ} {z : σ → ℂ}
    {f g : Family e μ} {s t : ℂ}

/-- The derivative attached to one letter. -/
noncomputable abbrev letter (H : Stratified e δ i c) (v : Basis α ℝ V)
    (a : α) : End ℝ (Family e μ) := D (stratifiedLaw H) (i (v a))

namespace Pair

theorem scalar (k : σ) (hk : b k = 2) : Pair H v b u χ z (u k) (z k) := by
  refine ⟨term [] k,?_,?_,?_⟩
  · have hh := term_pure (fun _ : α => 1) b [] k
    rwa [degree_nil,zero_add,hk] at hh
  · rw [evaluate_term,word_nil,one_apply_eq_self]
  · rw [symbol_term,List.map_nil,List.prod_nil,one_mul]

theorem first (a : α) (k : σ) (hk : b k = 1) :
    Pair H v b u χ z (letter H v a (u k)) (χ a * z k) := by
  refine ⟨term [a] k,?_,?_,?_⟩
  · have hh := term_pure (fun _ => 1) b [a] k
    rw [hk] at hh
    exact hh
  · simp only [evaluate_term,word_cons,word_nil,mul_apply_eq_comp,
      one_apply_eq_self,operators,extend_real,letter]
  · simp [symbol_term]

theorem second (a d : α) (k : σ) (hk : b k = 0) :
    Pair H v b u χ z (letter H v d (letter H v a (u k))) (χ d * χ a * z k) := by
  refine ⟨term [d,a] k,?_,?_,?_⟩
  · have hh := term_pure (fun _ => 1) b [d,a] k
    rw [hk] at hh
    exact hh
  · simp only [evaluate_term,word_cons,word_nil,mul_apply_eq_comp,
      one_apply_eq_self,operators,extend_real,letter]
  · simp [symbol_term]

theorem combination {ι : Type*} [Fintype ι] (k : ι → σ) (hk : ∀ j, b (k j) = 2)
    (a : ι → ℝ) :
    Pair H v b u χ z (∑ j, a j • u (k j)) (∑ j, a j • z (k j)) :=
  sum _ fun j _ => (scalar _ (hk j)).smul _

end Pair

variable [MeasurableSpace L]

def Matches (H : Stratified e δ i c) (v : Basis α ℝ V) (ν : Measure L)
    (b : σ → ℕ) (u : σ → Family e μ) (χ : α → ℂ) (z : σ → ℂ) : Prop :=
  ∀ ⦃f s⦄, Pair H v b u χ z f s → High (Square μ) ν f → s = 0

end Ordered

end QINilpotent.PaperI
