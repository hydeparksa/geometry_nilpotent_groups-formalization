module

public import QINilpotent.PaperI.OrderedSymbol.Terms
public import QINilpotent.PaperI.OrderedTorsion.Theorem

/-! Apply the monic criterion to the homogeneous degree-two relations
of an ordered system. Arbitrarily many equations can be imposed by
checking their symbols one at a time. -/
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
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
    [Finite α] [Finite σ] {τ : Type*}

theorem eliminate_coordinate (p : τ → α)
    (test : ∀ χ, χ ≠ 0 → (∀ j, χ (p j) = 0) → ∀ z, Matches H v ν b u χ z → z = 0)
    (k : σ) (powers : ∀ j, u k ∈ torsion (squareCosts μ) H ν (i (v (p j)))) :
    High (Square μ) ν (u k) := by
  let S := {r : Row α σ | (grading (fun _ => 1) b).pure 2 r ∧
    evaluate (operators μ H v) (fun k => ofReal (u k)) r ∈ complexHigh e μ ν (squareCosts μ)}
  have hom : Graded (fun _ => 1) b S := fun _ h => ⟨2,h.1⟩
  have res : Restricted (range p) S := by
    intro χ hc hp z hz
    refine test χ hc (fun j => hp (p j) (mem_range_self j)) z ?_
    rintro w a ⟨r,hr,er,sr⟩ hw
    rw [← sr]
    exact hz r ⟨hr,by rw [er]; exact (real_high_iff (squareCosts μ)).mpr hw⟩
  refine monic_real H (squareCosts μ) v (fun _ => one_pos) hom res
    (term_pure _ _ [] k) (fun _ h => h.2) ?_ ?_
  · rw [evaluate_term,word_nil,one_apply_eq_self]
  rintro _ ⟨j,rfl⟩
  exact powers j

end Ordered

end QINilpotent.PaperI
