module

public import QINilpotent.PaperI.ExteriorMove.Symbol

/-! A prefix in the first letter suffices for transfer. Its length is
added equally to all terms of the exterior relation. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer
variable {G H L M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {e : ExpChart G L} {d : ExpChart H M} {p : H →* G} {hp : Continuous p}
    {law : smoothLaw e} {law' : smoothLaw d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace G] [MeasurableSpace H] {ν : Measure G} {η : Measure H}
    {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {u : Family d μ} {v : Family e μ}
    {X Y : M} {P Q : L} {t N k : ℕ} {a b : ℝ} {f : ℕ → ℝ}
variable [BorelSpace H] [IsHaarMeasure η] [IsMulRightInvariant η]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : E →ₗ[ℝ] M} {δ : Dilations H} {c : ℕ} {T : Stratified d δ i c}
    {j : F →ₗ[ℝ] L} {ε : Dilations G} {m : ℕ} {R : Stratified e ε j m}
variable [BorelSpace G] [IsHaarMeasure ν]
    [IsInvInvariant ν] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace M] [BorelSpace M]
    [IsProbabilityMeasure μ] {D₀ ρ : ℝ} (strong : S.Strong) (J : Spatial S)
    (hσ : Shrinks σ e D₀ ρ) (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (hη : IsAddHaarMeasure (η.map d.exp.symm))

namespace Link

omit [MeasurableSpace G] [IsProbabilityMeasure μ] [IsInvInvariant ν] [BorelSpace H] [IsHaarMeasure η]
    [IsMulRightInvariant η] [BorelSpace G] [IsHaarMeasure ν] [MeasurableSpace L] [BorelSpace L]
    [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ L] [FiniteDimensional ℝ M] in
theorem add_prefix (R : Stratified e ε j m) (P : L) (Q : ℕ → L) (B N : ℕ) (f : ℕ → ℝ)
    (v : Family e μ) :
    (D (stratifiedLaw R) P ^ B) (correction R P Q N 0 f v) = correction R P Q N B f v := by
  rw [correction,correction,_root_.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,Nat.zero_add,← mul_apply_eq_comp,← pow_add]

variable (h : Link T R hp η ν σ S u v)
    (hx : d.logHom e p hp X = P) (hy : d.logHom e p hp Y = Q)
include strong J hσ hν hη h hx

theorem power
    (hi : High (Square μ) (η.map d.exp.symm) ((D (stratifiedLaw T) X ^ (k+1)) u)) :
    ∃ B : ℕ, High (Square μ) (ν.map e.exp.symm) ((D (stratifiedLaw R) P ^ (B+1)) v) := by
  obtain ⟨B,hB⟩ := (h.pure hx k).high strong J hσ hν T hη hi
  have he := (hB B le_rfl X).high
  rw [hx,← mul_apply_eq_comp,← pow_add,← Nat.add_assoc] at he
  exact ⟨B+k,he⟩

include hy in
theorem relation
    (hi : Relation T (η.map d.exp.symm) X (fun l => (d.ad X ^ l) Y) b k N 0 f u) :
    ∃ B : ℕ, Relation R (ν.map e.exp.symm) P (fun l => (e.ad P ^ l) Q) b k N B f v := by
  obtain ⟨B,hB⟩ := (h.mixed hx hy k N b f).high strong J hσ hν T hη hi
  have he := (hB B le_rfl X).high
  rw [hx,map_sub,← mul_apply_eq_comp,← pow_add,Nat.zero_add,← atHeight_pow,add_prefix] at he
  exact ⟨B,he⟩

end Link

end Exterior

end QINilpotent.PaperI
