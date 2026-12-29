module

public import QINilpotent.PaperI.NetLimits.Along

/-! A sample in the good set gives all the needed path tests uniformly, including after rebasing. -/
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
variable {Ω A T : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group A] [TopologicalSpace A]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {a : ExpChart A T}
    {p : Ω → A → Y} {u : G →* A} {H j π q₂ q₃}
    (S : GoodSets μ (Passing H a p u j π q₂ q₃ κ ε))
    {R : I → ℝ} {ω : I → Ω} {b : I → A}

theorem GoodSets.atScales (hp : 0 < κ) (he : 0 < ε) (hR : Tendsto R l atTop)
    (hs : ∀ᶠ s in l, R s ≤ r s ∧ r s ≤ (R s)^2 ∧ ω s ∈ S.good (R s) ∧
      ‖a.exp.symm (b s)‖ ≤ R s^(S.n (R s)+4)) :
    AtScales H j π q₂ q₃ l r (S.n ∘ R) κ (ε/2) (fun s => moved p u (ω s) (b s)) := by
  refine ⟨tendsto_atTop_mono' l (hs.mono fun _ h => h.1) hR,
    S.grows.comp hR,hp,half_pos he,?_⟩
  filter_upwards [hs] with s h
  exact S.holds _ _ h.2.2.1 _ h.2.2.2 _ h.1 h.2.1

end QINilpotent.PaperI.Geometry
