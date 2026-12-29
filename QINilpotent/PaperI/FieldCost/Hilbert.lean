module

public import QINilpotent.PaperI.FieldCost.Mixed

/-! Switching between a real field and its Hilbert-space representative preserves every power estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : ℝ → Ω → ℝ} {a b h : ℝ}

noncomputable def fieldVector {f : Ω → ℝ} (hf : HasMoments μ f) : Hilbert μ :=
  (hf 2 (by simp)).toLp f

theorem fieldVector_ae {f : Ω → ℝ} (hf : HasMoments μ f) :
    ⇑(fieldVector hf) =ᵐ[μ] f := MemLp.coeFn_toLp _

theorem fieldVector_all {f : Ω → ℝ} (hf : HasMoments μ f) : All (fieldVector hf) :=
  hf.congr (fieldVector_ae hf).symm

theorem FieldCost.budget {v : ℝ → Hilbert μ} (c : FieldCost μ a x)
    (e : ∀ r, ⇑(v r) =ᵐ[μ] x r) : v ∈ budget μ a :=
  ⟨fun r => (c.all r).congr (e r).symm,c.cost.mono fun r _ p _ _ => (lp_ae p (e r)).le⟩

theorem FieldCost.below {v : ℝ → Hilbert μ} (c : FieldCost μ a x)
    (e : ∀ r, ⇑(v r) =ᵐ[μ] x r) (ha : a < h) : Below h (moments v) :=
  (c.budget e).2.below ha

theorem FieldCost.of_vector {v : ℝ → Hilbert μ} (hv : ∀ r, All (v r))
    (c : Cost a (moments v)) (e : ∀ r, ⇑(v r) =ᵐ[μ] x r) :
    FieldCost μ a x :=
  ⟨fun r => HasMoments.congr (hv r) (e r),c.mono fun r _ p _ _ => (lp_ae p (e r)).ge⟩

end QINilpotent.PaperI.Scaling
