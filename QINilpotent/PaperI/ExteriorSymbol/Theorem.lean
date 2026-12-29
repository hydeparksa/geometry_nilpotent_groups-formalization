module

public import QINilpotent.PaperI.ExteriorSymbol.Equal
public import QINilpotent.PaperI.EstimatePerturb.Finite

/-! For a shorter exterior letter the mixed part is cheaper by the constant gap 3 − b. Repeated descent in the common height eliminates it. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open FiniteType ComplexPair Scaling Ordered

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Stratified e δ i c} {v : Basis (Fin 3) ℝ V}
    {k d : ℕ} {u f g : Family e μ} {χ : Fin 3 → ℂ} {z : Unit → ℂ} {s t : ℂ}
    [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {N m : ℕ} {a : ℕ → ℝ} {b : ℝ} {j l : ℕ}

open Areas

variable (H : Stratified e δ i c) (v : Basis (Fin 3) ℝ V)
    (hy : High (Square μ) ν ((letter H v 1 ^ j) u))
    (hr : High (Square μ) ν ((letter H v 2 ^ l) u))

include hy hr

theorem tested (hb : b ≤ 3)
    (hx : Relation H ν (i (v 0)) (fun r => (e.ad (i (v 0)) ^ r) (i (v 1))) b k N m a u)
    (start : ∃ r, High (Square μ) ν (atHeight r u)) :
    High (Square μ) ν u := by
  rcases hb.eq_or_lt with rfl | lt
  · exact tested_equal H v hy hr hx
  suffices High (Square μ) ν (atHeight 0 u) by rwa [atHeight_id] at this
  refine Perturb.descend (Q := fun t => High (Square μ) ν (atHeight t u)) (sub_pos.mpr lt)
    (fun le h => h.higher le) ?_ start
  intro t ht paid
  apply High.of_powers H (squareCosts μ) v
  intro r
  fin_cases r
  · refine ⟨m+(k+1+N),?_⟩
    unfold Relation at hx
    have h := hx.atHeight ht
    rw [atHeight_sub,atHeight_pow,atHeight_comp] at h
    suffices h' : High (Square μ) ν (atHeight (t+(3-b)) (correction H (i (v 0))
        (fun r => (e.ad (i (v 0)) ^ r) (i (v 1))) N m a u)) by
      have h'' := h.add (squareCosts μ) h'
      rw [sub_add_cancel] at h''
      exact h''
    rw [correction,atHeight_sum]
    apply High.sum (squareCosts μ)
    intro l _
    rw [atHeight_smul,atHeight_pow,atHeight_D]
    exact ((paid.derivative (squareCosts μ) H _).power_D (squareCosts μ) H _ _).smul
      (squareCosts μ) _
  · refine ⟨j,?_⟩
    rw [← atHeight_pow]
    exact hy.atHeight ht
  · refine ⟨l,?_⟩
    rw [← atHeight_pow]
    exact hr.atHeight ht

end Exterior

end QINilpotent.PaperI
