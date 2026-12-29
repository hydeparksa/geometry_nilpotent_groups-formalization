module

public import QINilpotent.PaperI.ExteriorWindow.Split
public import QINilpotent.PaperI.ExteriorWindow.Return

/-! Completion of the first case. A power in the exterior direction and
the derivative supplied by the auxiliary window give the two pure powers. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Geometry
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {c : ℕ} (C : CentralFiltration e c)
variable (h : Signal e S α)
namespace Signal
variable {X Y : L} {a b : ℝ} {m : ℕ}
    (hb : 1 < b) (ha : 0 < a)

include hb ha

theorem first (hX : PairPower C m X Y b a (Scalar.integral e S α) h.cont)
    (win : ∃ p q, ReturnWindow e S Y a 1 (α Y) p q) :
    Result e S α X b := by
  let k := c+m+1
  let W := Free.model (Bool → ℝ) (show 0 < k by unfold k; omega)
  let v := Ordered.Data.basis Bool
  have lc : c ≤ k := by unfold k; omega
  have lm : m ≤ k := by unfold k; omega
  let Z := fun j : Bool => cond j Y X
  let w := fun j : Bool => cond j a b
  have pos (j : Bool) : 0 < w j := by cases j; exact zero_lt_one.trans hb; exact ha
  let π := W.hom C lc (v.constr ℝ Z)
  let σ := weighted W.substitution v w
  have hπ : Continuous π := W.cont _ _ _
  have y : Corresponds W.e σ π e (W.i (v true)) Y a := maps_letter C W v lc Z w pos true
  have list := weighted_letters W.substitution v w pos
  obtain ⟨_,_,sh⟩ := list.shrinks W.H v
  apply Transport.with_haar W.H
  intro _ _ ν _ _ _ _ _ _ hν
  let _ := hν
  refine h.return_on C hπ W.H v list (W.letter C lc v Z) hν ?_ false hb
  apply High.of_powers W.H (squareCosts μ) v
  rintro (_|_)
  · obtain ⟨B,hB⟩ := hX W v lc lm ν hν
    exact ⟨B+1,hB⟩
  obtain ⟨p,q,hq⟩ := win
  refine ⟨1,?_⟩
  rw [pow_one]
  exact h.derivative C hπ y W.H hν sh ha hq

end Signal

end Exterior

end QINilpotent.PaperI
