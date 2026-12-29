module

public import QINilpotent.PaperI.NetRange.Compare

/-! The three scaled outputs and the residual ordinary projection of equation (nets). -/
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
variable {Y B Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (j : V →ₗ[ℝ] Y) (π : Y →ₗ[ℝ] V)
    (q₂ : L →ₗ[ℝ] B) (q₃ : L →ₗ[ℝ] Z)
variable {ι : Type*} {τ : Triple V Z} (f : Flag.Frame τ ι)

structure WeightedTests (z : List V → Y × L) (n : ℕ) (r t ε : ℝ) : Prop where
  off : ∀ w, Sized n w → ‖offRead j π L (z (w.map (stretch f r t)))‖ ≤ r^(1-ε)
  first : WeightedChecks H f q₃ (fun w => firstRead π L (z w)) n r t (r^(1-ε))
  second : WeightedChecks H f q₃ (fun w => secondRead H q₂ q₃ Y (z w)) n r t (r^(2-ε))
  top : WeightedChecks H f q₃ (fun w => topRead H q₃ Y (z w)) n r t (r^(3-ε))

variable {H j π q₂ q₃ f} {k n : ℕ} {r t ε ρ : ℝ} {z : List V → Y × L}

theorem PathTests.stretched {δ : G →* G} (cont : Continuous δ)
    (act : ∀ v, δ (H.horizontal.lift v) = H.horizontal.lift (stretch f r t v))
    (hr : 0 < r) (ht : 0 < t)
    (hf : ∀ w, Sized n w → Fits k ρ (w.map (stretch f r t)))
    (h : PathTests H j π q₂ q₃ z k ρ r ε) :
    WeightedTests H j π q₂ q₃ f z n r t ε :=
  ⟨fun w hw => h.off _ (hf w hw),h.first.stretched cont act hr ht hf,
    h.second.stretched cont act hr ht hf,h.top.stretched cont act hr ht hf⟩

end QINilpotent.PaperI.Geometry
