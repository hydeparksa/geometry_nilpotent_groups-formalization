module

public import QINilpotent.PaperI.NetLimits.Scale

/-! Deterministic hypotheses along a family of good samples with moving bases. -/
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
variable {I : Type*} {l : Filter I} {r : I → ℝ} {k : I → ℕ} {κ ε : ℝ}
variable {p : I → G → Y} {K : ℝ≥0}

noncomputable def samplePath (π : Y →ₗ[ℝ] V) (x : G → Y) (w : List V) : Y × L :=
  (x (wordPoint H w),e.exp.symm (travel H (π ∘ x) w))

structure AtScales (l : Filter I) (r : I → ℝ) (k : I → ℕ) (κ ε : ℝ) (p : I → G → Y) :
    Prop where
  large : Tendsto r l atTop
  grows : Tendsto k l atTop
  room : 0 < κ
  gain : 0 < ε
  tests : ∀ᶠ h in l, PathTests H j π q₂ q₃ (samplePath H π (p h)) (k h) (r h^(1+κ)) (r h) ε

variable {H j π q₂ q₃}

theorem AtScales.fits (h : AtScales H j π q₂ q₃ l r k κ ε p) (w : List V) :
    ∀ᶠ s in l, Fits (k s) (r s^(1+κ)) (w.map (fun v => r s • v)) :=
  fixed_fits h.large h.grows h.room w

end QINilpotent.PaperI.Geometry
