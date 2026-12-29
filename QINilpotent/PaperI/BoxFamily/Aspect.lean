module

public import QINilpotent.PaperI.BoxFamily.Compact

/-! At fixed aspect ratio ordinary convergence suffices, even at points depending on the scale. -/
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
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable {l : Ultrafilter ℕ} {R r : ℕ → ℝ} {ω : ℕ → Ω} {b : ℕ → G}
    {F : G → V} [IsIsometricSMul G G]

theorem Family.box_limit (t : ℝ) (hr : ∀ᶠ n in (l : Filter ℕ), 0 < r n)
    (lim : ∀ x, Tendsto (fun n => M.ordinary D (ω n) (b n) (r n) x) (l : Filter ℕ) (𝓝 (F x)))
    {w : ℕ → G} {x : G} (hw : Tendsto w (l : Filter ℕ) (𝓝 x)) :
    Tendsto (fun n => M.box f U (ω n) (b n) (r n) t (w n)) (l : Filter ℕ)
      (𝓝 (normalBox f (aspect f U t) t F x)) := by
  have he := ((aspect_cont f U t).tendsto x).comp hw
  have q := moving_limit (K := M.K) (hr.mono fun n h => M.ordinary_lip D (ω n) (b n) h)
    (lim (aspect f U t x)) he
  let L := (clean f).comp (stretch f 1 t⁻¹)
  exact (L.continuous_of_finiteDimensional.tendsto _).comp q

end QINilpotent.PaperI.Geometry
