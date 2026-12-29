module

public import QINilpotent.PaperI.PowerAdapted.Extend

/-! Full-list estimates supply the same ray exponent for every homogeneous direction. The weight-one layer includes the entire first kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

universe v
variable {G L U Z : Type*} {κ : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {N : Submodule ℝ L}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {P : L →ₗ[ℝ] U} {f : Flag.Frame t κ}
    {d : Dual ℝ U → G → ℝ≥0∞ → ℝ}

def ListPowers (e : ExpChart G L) (N : Submodule ℝ L) (P : L →ₗ[ℝ] U) (f : Flag.Frame t κ)
    (d : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop :=
  ∀ {ι : Type v} [Fintype ι] (X : ι → L) (w : ι → ℚ), (∀ j, X j ∈ N) →
    N ≤ Submodule.span ℝ (range X) → Marks f (P ∘ X) w →
      ∀ k j, RayPower e (d (reading f k)) (X j) ((f.w k:ℝ) / ((w j:ℝ) + 1/2))

def FlowPowers (e : ExpChart G L) (N : Submodule ℝ L) (P : L →ₗ[ℝ] U) (f : Flag.Frame t κ)
    (d : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop :=
  ∀ k Y, Y ∈ N → ∀ r ∈ Icc (1/2:ℚ) 1, P Y ∈ f.layer r →
    RayPower e (d (reading f k)) Y ((f.w k:ℝ) / ((r:ℝ) + 1/2))

variable [FiniteDimensional ℝ L] [Fintype κ]
    (onto : Function.Surjective (P.comp N.subtype))

include onto in
theorem ListPowers.flows (lp : ListPowers e N P f d) : FlowPowers e N P f d := by
  intro k Y hY r hr hm
  obtain ⟨_,X,w,hx,span,m,h₁,h₂⟩ := adapted_list P f onto hY hr hm
  simpa only [h₁,h₂] using lp X w hx span m k none

end QINilpotent.PaperI.Powers
