module

public import QINilpotent.PaperI.EstimateCharacter.Complex
public import QINilpotent.PaperI.EstimateFlux.Horizontal

/-! The representation of the differential system on complexified real
weak pairings. Nilpotence is checked on the actual invariant fields.
The error subspace is saturated by the compact divergence estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

open FiniteType ComplexPair

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι κ : Type*} (H : Stratified e δ i c)

/-- Weak operators on the complexification. -/
noncomputable def operators (μ : Measure Ω) (H : Stratified e δ i c) (z : ι → V)
    (j : ι) : End ℂ (ComplexPair (Family e μ)) :=
  ComplexPair.extend (D (stratifiedLaw H) (i (z j)))

variable [FiniteDimensional ℝ L]

theorem D_commutator (x y : L) :
    D (μ := μ) (stratifiedLaw H) (e.ad x y) =
      D (stratifiedLaw H) x * D (stratifiedLaw H) y -
      D (stratifiedLaw H) y * D (stratifiedLaw H) x :=
  LinearMap.ext fun _ => D_bracket H x y

theorem nested_stratum (μ : Measure Ω) (z : ι → V) (n : ℕ) (w : Fin (n+1) → ι) :
    ∃ x ∈ stratum e i n,
      nested (operators μ H z) n w = ComplexPair.extend (D (stratifiedLaw H) x) := by
  induction n with
  | zero => exact ⟨_,mem_first_stratum _ _ (z (w 0)),rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,eq⟩ := ih (Fin.tail w)
    exact ⟨_,mem_next_stratum (z (w 0)) hx,by
      rw [nested,eq,D_commutator H,extend_sub,extend_mul,extend_mul]
      rfl⟩

theorem operators_step (μ : Measure Ω) (z : ι → V) {n : ℕ} (le : c ≤ n+1) :
    central (operators μ H z) n := by
  intro j w
  apply sub_eq_zero.mp
  rw [← nested_cons]
  obtain ⟨x,hx,eq⟩ := nested_stratum H μ z _ (Fin.cons j w)
  rw [H.higher_zero le,Submodule.mem_bot] at hx
  rw [eq,hx,map_zero,extend_zero]

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {P : (ℕ → Ω → ℝ) → Prop} (C : Costs P)

/-- High estimates on all real projections of a complex pairing. -/
def complexHigh (e : ExpChart G L) (μ : Measure Ω) (ν : Measure L) (C : Costs P) :
    Submodule ℂ (ComplexPair (Family e μ)) where
  carrier := {f | ∀ z, High P ν (f.part z)}
  zero_mem' := fun _ => High.zero C _
  add_mem' := fun hf hg z => (hf z).add C (hg z)
  smul_mem' := fun c _ hf z => hf (z*c)

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν] in
theorem real_high_iff {u : Family e μ} :
    ofReal u ∈ complexHigh e μ ν C ↔ High P ν u := by
  constructor
  · intro h
    simpa only [ofReal_one] using h 1
  · exact fun h z => h.smul C z.re

theorem high_stable (z : ι → V) :
    Stable (operators μ H z) (complexHigh e μ ν C) := by
  intro j x h t
  exact (h t).derivative C H _

theorem high_saturated (v : Basis ι ℝ V) :
    Saturated (operators μ H v) (complexHigh e μ ν C) := by
  intro x h z
  exact High.of_generators H C v fun j => h j z

variable [Finite ι] [Finite κ] {a : ι → ℕ} {b : κ → ℕ} {S : Set (Row ι κ)}

/-- Paper I §3, le:char. Both the square and the bounded estimates are
instances of this result. The formal degrees a are independent of the
dilations in H. -/
theorem character (v : Basis ι ℝ V) (ha : ∀ j, 0 < a j) (hom : Graded a b S)
    (test : injectiveSymbols S) {f : κ → ComplexPair (Family e μ)}
    (h : ∀ r ∈ S, evaluate (operators μ H v) f r ∈ complexHigh e μ ν C) :
    ∀ j, f j ∈ complexHigh e μ ν C :=
  character_criterion ha hom test (operators_step H μ v (n := c) (by omega))
    (high_stable H C v) (high_saturated H C v) h

theorem character_real (v : Basis ι ℝ V) (ha : ∀ j, 0 < a j) (hom : Graded a b S)
    (test : injectiveSymbols S) {f : κ → Family e μ}
    (h : ∀ r ∈ S, evaluate (operators μ H v) (fun j => ofReal (f j)) r ∈ complexHigh e μ ν C) :
    ∀ j, High P ν (f j) := fun j =>
  (real_high_iff C).mp (character H C v ha hom test h j)

end QINilpotent.PaperI.Estimates
