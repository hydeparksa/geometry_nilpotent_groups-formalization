module

public import QINilpotent.PaperI.BoxRecords.Dyadic

/-! Admissible tests at one dyadic aspect ratio and the desired uniform power bound. -/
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
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}

def SmallAt (κ σ C R : ℝ) (ω : Ω) (m : ℕ) :=
  ∀ (b : G) (r : ℝ), BoxRange κ R (aspectAt m) r (dist 1 b) → ∀ w ∈ Q,
    ‖M.error f U ω b r (aspectAt m) w‖ ≤ C * aspectAt m^(-σ)

def BoxGain (κ σ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ ω, M.good R ω → ∀ m,
    SmallAt f M U Q κ σ C R ω m

def FixedBound (d C : ℝ) :=
  ∀ t : ℝ, 1 ≤ t → ∀ᶠ R : ℝ in atTop,
    ∀ ω b r, M.range R ω b r → ∀ w ∈ Q, ‖M.error f U ω b r t w‖ ≤ C * t^(-d)

variable {f M U Q}

omit [FiniteDimensional ℝ V]

theorem FixedBound.early (h : FixedBound f M U Q d C) (hc : 0 ≤ C)
    (hs : 0 < σ) (hd : σ ≤ d) (κ : ℝ) (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ m ≤ n, ∀ ω, M.good R ω → SmallAt f M U Q κ σ (bar C σ n) R ω m := by
  apply (Set.finite_Iic n).eventually_all.mpr
  intro m _
  filter_upwards [h _ (aspect_ge m)] with R hR ω hω b r hr w hw
  refine (hR ω b r ⟨hω,hr.lo,hr.hi,hr.centre dist_nonneg⟩ w hw).trans ?_
  have hp := aspect_pos m
  have hb := bar_ge hc hs n
  exact mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le (aspect_ge m) (neg_le_neg hd))
    (by positivity) (hc.trans hb)

end QINilpotent.PaperI.Geometry
