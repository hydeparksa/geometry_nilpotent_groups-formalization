module

public import QINilpotent.PaperI.UpperPassive.Isotropic

/-! The visible estimates put the next passive stage in the common kernel and identify the two consequences of the alternating transport. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {F : Submodule ℝ U → Submodule ℝ U} {S : Submodule ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
variable {G ι : Type*} [Group G] [TopologicalSpace G] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {D : Diagonal T ι}
    {J JS JC : Subgroup G} {w : Dual ℝ U → G → ℝ≥0∞ → ℝ}
    (rates : HiddenPowers D J JS JC w)

include rates in
theorem hidden_stage : remaining JS w ≤ T.common := by
  obtain ⟨s,h₀,h₁,h⟩ := rates.passive
  intro x hx
  refine (D.common x).mpr ⟨fun i => ?_,fun i => ?_⟩
  · exact mem_remaining.mp hx _ ⟨s,h₀,by linarith,h i⟩
  exact mem_remaining.mp hx _ ⟨3/4,by norm_num,by norm_num,rates.measured i _ (by norm_num)⟩

structure Isotropic (F : Submodule ℝ U → Submodule ℝ U) (T : Triple U ℝ)
    (τ : U →ₗ[ℝ] Dual ℝ U) : Prop where
  hidden : F T.first ≤ T.common
  iso : F T.first ≤ orth τ (F T.first)
  gain : F (T.first ⊓ orth τ (F T.first)) ≤ orth τ T.first

include rates in
theorem Passive.conclude [FiniteDimensional ℝ U] (h : Passive F T.first τ) (mono : Monotone F)
    (step : F T.first = remaining JS w) (skew : ∀ a b, τ a b = -τ b a)
    (inside : stable F ≤ T.common) (zero : stable F ≤ orth τ (stable F)) :
    Isotropic F T τ := by
  have lower : F T.first ≤ T.common := step ▸ hidden_stage rates
  have hs := lower.trans T.common_le_first
  have he := inside.trans T.common_le_first
  exact ⟨lower,h.isotropic mono hs he zero,h.gain mono hs he zero skew⟩

end QINilpotent.PaperI.Upper
