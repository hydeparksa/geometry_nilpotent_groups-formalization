module

public import QINilpotent.PaperI.EstimateCharacter.System
public import QINilpotent.PaperI.EstimateTests.Square

/-! One pure power of each generator suffices. The exponents of the
powers need not be equal and the list may have no letters. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

open FiniteType ComplexPair

variable {ι : Type*}

theorem power_word (M : Type*) [AddCommGroup M] [Module ℂ M]
    (X : ι → End ℂ M) (j : ι) (k : ℕ) :
    word X (List.replicate k j) = (X j)^k := by
  simp [word,List.prod_replicate]

theorem pure_symbols (k : ι → ℕ) :
    injectiveSymbols (range fun j => term (List.replicate (k j) j) ()) := by
  intro χ hχ f hf
  obtain ⟨j,hj⟩ : ∃ j, χ j ≠ 0 := Function.ne_iff.mp hχ
  have a := hf _ (mem_range_self j)
  rw [symbol_term,List.map_replicate,List.prod_replicate] at a
  funext u
  cases u
  exact (mul_eq_zero.mp a).resolve_left (pow_ne_zero _ hj)

theorem pure_powers {M : Type*} [AddCommGroup M] [Module ℂ M] [Finite ι]
    {X : ι → End ℂ M} {N : Submodule ℂ M} {x : M} {n : ℕ}
    (step : central X n) (stable : Stable X N) (sat : Saturated X N)
    (h : ∀ j, ∃ k : ℕ, (X j ^ k) x ∈ N) : x ∈ N := by
  choose k hk using h
  let S := range fun j => term (List.replicate (k j) j) ()
  have hom : Graded (fun _ : ι => 1) (fun _ : Unit => 0) S := by
    rintro _ ⟨j,rfl⟩
    exact ⟨_,term_pure _ _ _ _⟩
  apply character_criterion (u := fun _ => x) (fun _ => one_pos) hom (pure_symbols k)
    step stable sat _ ()
  rintro _ ⟨j,rfl⟩
  rw [evaluate_term,power_word]
  exact hk j

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasurableSpace L]
    {P : (ℕ → Ω → ℝ) → Prop} {ν : Measure L} {m n : ℕ} {u : Family e μ}
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]
    (H : Stratified e δ i c) (C : Costs P)

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem operator_power (z : ι → V) (j : ι) (k : ℕ) :
    (operators μ H z j ^ k) (ofReal u) = ofReal ((D (stratifiedLaw H) (i (z j)) ^ k) u) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' (D _ _),mul_apply_eq_comp,mul_apply_eq_comp,ih]
    exact extend_real _ _

include C in
theorem High.of_powers [Finite ι] (v : Basis ι ℝ V)
    (h : ∀ j, ∃ k : ℕ, High P ν ((D (stratifiedLaw H) (i (v j)) ^ k) u)) :
    High P ν u := by
  apply (real_high_iff C).mp
  apply pure_powers (operators_step H μ v (n := c) (by omega))
    (high_stable H C v) (high_saturated H C v)
  intro j
  obtain ⟨k,hk⟩ := h j
  exact ⟨k,by rw [operator_power]; exact (real_high_iff C).mpr hk⟩

end QINilpotent.PaperI.Estimates
