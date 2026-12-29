module

public import QINilpotent.PaperI.ExteriorSymbol.Bracket

/-! At the endpoint the relation has constant coefficients. Its mixed part disappears when the second frequency vanishes. -/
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

theorem tested_equal
    (hx : Relation H ν (i (v 0)) (fun r => (e.ad (i (v 0)) ^ r) (i (v 1))) 3 k N m a u) :
    High (Square μ) ν u := by
  let S := {r : Row (Fin 3) Unit | (∃ d, (grading (degrees k) (fun _ => 0)).pure d r) ∧
    evaluate (operators μ H v) (fun _ => ofReal u) r ∈ complexHigh e μ ν (squareCosts μ)}
  have hom : Graded (degrees k) (fun _ : Unit => 0) S := fun _ h => h.1
  have pos (j : Fin 3) : 0 < degrees k j := by fin_cases j <;> simp [degrees]
  refine character_real H (squareCosts μ) v pos hom ?_ (f := fun _ => u) (fun _ h => h.2) ()
  intro χ hn z hz
  have vanish {f : Family e μ} {s : ℂ} {d : ℕ} :
      Witness H v k u χ z d f s → High (Square μ) ν f → s = 0 := by
    rintro ⟨r,h,e,w⟩ h'
    rw [← w]
    exact hz r ⟨⟨d,h⟩,by rw [e]; exact (real_high_iff (squareCosts μ)).mpr h'⟩
  have first := Witness.unit (H := H) (v := v) (χ := χ) (z := z) (u := u) (k := k)
  funext x
  cases x
  change z () = 0
  by_cases e₁ : χ 1 = 0
  · by_cases e₂ : χ 2 = 0
    · have e₀ : χ 0 ≠ 0 := fun h => hn (funext fun j => by
        fin_cases j; exact h; exact e₁; exact e₂)
      rw [Relation,sub_self,atHeight_id] at hx
      exact (mul_eq_zero.mp (vanish (Witness.mixed e₁ _ _ _) hx)).resolve_left (pow_ne_zero _ e₀)
    exact (mul_eq_zero.mp (vanish (first.power 2 l) hr)).resolve_left (pow_ne_zero _ e₂)
  exact (mul_eq_zero.mp (vanish (first.power 1 j) hy)).resolve_left (pow_ne_zero _ e₁)

end Exterior

end QINilpotent.PaperI
