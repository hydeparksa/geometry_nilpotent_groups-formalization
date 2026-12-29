module

public import QINilpotent.PaperI.UpperCharacter.Evaluation

/-! Application of the character criterion to the time equation and pure powers on all other letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open PaperII.FiniteType Estimates.ComplexPair

variable {ι κ Λ : Type} [Fintype ι]
    {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {Δ : Dilations G} {c : ℕ}
    (H : Stratified e Δ i c) (v : Basis (Axis ι κ Λ) ℝ V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : ι → ℝ) (u : Family e μ)
local notation "∂₀" => letter H v
variable [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν] [Fintype κ] [Fintype Λ]
local notation "Good₀" => High (Square μ) ν

theorem clock_criterion
    (heat : Good₀ (∂₀ .clock u - ∑ j : ι, a j • ∂₀ (.space (some j)) (∂₀ (.space (some j)) u)))
    (pure : ∀ j, j ≠ .clock → ∃ k : ℕ, Good₀ ((∂₀ j ^ k) u)) :
    Good₀ u := by
  let C := squareCosts μ
  let S := {r : Row (Axis ι κ Λ) Unit |
    (∃ d, (grading formal (fun _ => 0)).pure d r) ∧
    evaluate (operators μ H v) (fun _ => ofReal u) r ∈ complexHigh e μ ν C}
  have gr : Graded formal (fun _ => 0) S := fun _ h => h.1
  have pos (j : Axis ι κ Λ) : 0 < formal j := by cases j <;> simp [formal]
  refine character_real H C v pos gr ?_ (f := fun _ => u) (fun _ h => h.2) ()
  intro χ hn z hz
  by_contra h0
  have nz : z () ≠ 0 := fun h => h0 (funext fun j => by cases j; exact h)
  have off (j : Axis ι κ Λ) (ne : j ≠ .clock) : χ j = 0 := by
    obtain ⟨k,hk⟩ := pure j ne
    have Hk := hz (term (List.replicate k j) ()) ⟨⟨_,term_pure _ _ _ _⟩,by
      rw [evaluate_term,power_word,operator_power]
      exact (real_high_iff C).mpr hk⟩
    rw [symbol_term,List.map_replicate,List.prod_replicate] at Hk
    by_contra e
    exact mul_ne_zero (pow_ne_zero _ e) nz Hk
  have c := hz (clockRow a) ⟨⟨_,clock_pure a⟩,by
    rw [clock_evaluate]
    exact (real_high_iff C).mpr heat⟩
  rw [clock_symbol a χ z off] at c
  apply hn
  ext j
  by_cases hj : j = .clock
  · subst j; exact (mul_eq_zero.mp c).resolve_right nz
  exact off j hj

end QINilpotent.PaperI.Upper
