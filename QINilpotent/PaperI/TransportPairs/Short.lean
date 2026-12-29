module

public import QINilpotent.PaperI.TransportPairs.Split

/-! The two tests for shortness. Two inner rows cost less than a unit, and so does a regular row paired with a one-sided row. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A B : Submodule ℝ U}
variable {X Y : Submodule ℝ (Dual ℝ U)}
    {C : Submodule ℝ (U →ₗ[ℝ] Dual ℝ U)}

theorem short_of_readings [FiniteDimensional ℝ U] {i : U}
    {cost : Dual ℝ U → ℝ → Prop} {a b c : ℝ} (le : radical T ≤ B)
    (inner : ∀ y ∈ B, (T.T i).flip y ∈ X) (all : ∀ y, (T.T i).flip y ∈ Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (regular : ∀ l ∈ (radical T).dualAnnihilator, cost l a)
    (cheap : ∀ l ∈ X, cost l c) (sided : ∀ l ∈ Y, cost l b)
    (ha' : a < 1/2) (hc' : c < 1/2) (hab : a+b < 1) :
    T.T i ∈ shortPairs cost := by
  have rr := pairs_of_cost ha ha regular regular (by linarith)
  have ii := pairs_of_cost hc hc cheap cheap (by linarith)
  have ir := pairs_of_cost hc ha cheap regular (by linarith)
  have ri := pairs_of_cost ha hc regular cheap (by linarith)
  have sr := pairs_of_cost hb ha sided regular (by linarith)
  have rs := pairs_of_cost ha hb regular sided hab
  exact split_pairs le inner all ((ii.sup_right ir).sup_left (ri.sup_right rr))
    rs (sr.sup_left rr)

end QINilpotent.PaperI.Transport
