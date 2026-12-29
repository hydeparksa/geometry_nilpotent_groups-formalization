module

public import QINilpotent.PaperI.NetRange.Relator
public import QINilpotent.PaperI.NetRange.Count

/-! Transfer both tests to words of bounded size before changing their lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ} {δ : G →* G} (cont : Continuous δ)
    (act : ∀ v, δ (H.horizontal.lift v) = H.horizontal.lift (stretch f r t v))
variable {q₃ : L →ₗ[ℝ] Z} {w v : List V} {y : L}
variable {E : Type*} [NormedAddCommGroup E] {z : List V → E} {k n : ℕ} {ρ B : ℝ}

structure WeightedChecks (q₃ : L →ₗ[ℝ] Z) (z : List V → E) (n : ℕ) (r t B : ℝ) : Prop where
  equal : ∀ w v, Sized n w → Sized n v → wordPoint H w = wordPoint H v →
    ‖z (w.map (stretch f r t)) - z (v.map (stretch f r t))‖ ≤ B
  cubic : ∀ w, Sized n w → ∀ y, wordPoint H w = e.exp y → y ∈ relators e i q₃ →
    (t = 1 ∨ ∃ s, y ∈ cubics H f s) → ‖z (w.map (stretch f r t))‖ ≤ B

variable {H f}
include cont act in
omit [FiniteDimensional ℝ V] in
theorem Checks.stretched (hr : 0 < r) (ht : 0 < t)
    (hf : ∀ w, Sized n w → Fits k ρ (w.map (stretch f r t)))
    (h : Checks H (relators e i q₃) z k ρ B) :
    WeightedChecks H f q₃ z n r t B := by
  constructor
  · intro w v hw hv he
    apply h.equal _ _ (hf w hw) (hf v hv)
    rw [stretch_point H f act,stretch_point H f act,he]
  · intro w hw y he hy hs
    exact h.cubic _ (hf w hw) (stretch_relator H f cont act hr ht he hy hs)

end QINilpotent.PaperI.Geometry
