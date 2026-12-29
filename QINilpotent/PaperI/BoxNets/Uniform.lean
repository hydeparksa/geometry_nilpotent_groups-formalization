module

public import QINilpotent.PaperI.BoxNets.Top

/-! At each fixed word the admissibility and probe estimates apply for all sufficiently late crossings. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

namespace Record
variable {Y B E : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j₀ : V →ₗ[ℝ] Y} {π : Y →ₗ[ℝ] V} {q₂ : L →ₗ[ℝ] B} {q₃ : L →ₗ[ℝ] E}
    [Fintype ι] {α : ℝ} {k : ℝ → ℕ} (z : ∀ n : ℕ, Record f M U Q κ σ C n)

theorem raw_of_probe (hk : Tendsto k atTop atTop)
    (h : ∀ᶠ n in atTop, ∃ a, Probe (z n) j₀ π q₂ q₃ (k (z n).R) α a)
    (kill : ∀ x y v, τ.T x y v = 0 → q₃ (H.tensor.T x y v) = 0) : Raw z q₃ α := by
  constructor
  · intro w v hw
    filter_upwards [h,fits z hk w,fits z hk v] with n hn h₁ h₂
    exact hn.choose_spec.middle h₁ h₂ hw
  · intro w v hw
    filter_upwards [h,fits z hk w,fits z hk v] with n hn h₁ h₂
    exact hn.choose_spec.top h₁ h₂ hw
  · intro a b d x y u w hx hy hu gt hw
    filter_upwards [h,fits z hk w] with n hn h₁
    exact hn.choose_spec.above h₁ kill hx hy hu gt hw

end Record

end QINilpotent.PaperI.Geometry
