module

public import QINilpotent.PaperI.ExteriorChain.Descent

/-! Exterior lengths cancel the number of shifts along a given row.
The terminal row retains exactly the cost of the transitions. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Scaling Areas
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    (H : Stratified e δ i c)
    {X Y : L} {u : Family e μ}
    {k N : ℕ} {a b d : ℝ} {Y' : ℕ → L} {z : ℕ → ℕ → Family e μ}

noncomputable def level (b : ℝ) (z : ℕ → ℕ → Family e μ) (h j : ℕ) :=
  atHeight (1-b*(h+(j:ℝ))) (z h j)

theorem weighted_step (h j : ℕ) {w r : Family e μ}
    (hstep : atHeight b (D (stratifiedLaw H) X (z h j)) -
      atHeight (a+b*j) (D (stratifiedLaw H) Y w) = z h (j+1) - z (h+1) j + r)
    (cost : High (Square μ) ν (atHeight (1+a-b*(h+1:ℝ)) w))
    (er : ∀ t : ℝ, High (Square μ) ν (atHeight t r)) :
    High (Square μ) ν (D (stratifiedLaw H) X (level b z h j) -
       level b z h (j+1) + level b z (h+1) j) := by
  let t : ℝ := 1-b*((h:ℝ)+j+1)
  have he := congrArg (atHeight t) hstep
  rw [atHeight_sub,atHeight_comp,atHeight_comp,atHeight_add,atHeight_sub,
    show t+b=1-b*(h+(j:ℝ)) by unfold t; ring,
    show t+(a+b*j)=1+a-b*(h+1:ℝ) by unfold t; ring] at he
  unfold level
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,
    show (h:ℝ)+(j+1)=h+j+1 by ring,show (h:ℝ)+1+j=h+j+1 by ring]
  convert (cost.derivative (squareCosts μ) H Y).add (squareCosts μ) (er t) using 1
  rw [atHeight_D,atHeight_D] at he
  rw [sub_eq_iff_eq_add.mp he]
  unfold t
  abel

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem weighted_last (j : ℕ)
    (term : z (k+1) j = atHeight (a+b*j) (D (stratifiedLaw H) Y (d • u)))
    (degree : d ≠ 0 → a = b*k+3) :
    level b z (k+1) j =
      d • atHeight (3-b) (D (stratifiedLaw H) Y (atHeight 1 u)) := by
  rw [level,term,atHeight_comp,map_smul,atHeight_smul,← atHeight_D,atHeight_comp]
  by_cases hd : d = 0
  · rw [hd,zero_smul,zero_smul]
  rw [degree hd,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

end Exterior

end QINilpotent.PaperI
