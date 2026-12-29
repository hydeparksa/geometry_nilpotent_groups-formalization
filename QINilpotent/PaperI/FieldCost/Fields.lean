module

public import QINilpotent.PaperI.CostQuotient.Gain

/-! Power estimates for fields represented by actual measurable functions. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : ℝ → Ω → ℝ} {a b h : ℝ}

structure FieldCost (μ : Measure Ω) (a : ℝ) (x : ℝ → Ω → ℝ) : Prop where
  all : ∀ r, HasMoments μ (x r)
  cost : Cost a (fun r p => lpNorm (x r) p μ)

namespace FieldCost

theorem congr (hx : FieldCost μ a x) (eq : ∀ r, x r =ᵐ[μ] y r) : FieldCost μ a y :=
  ⟨fun r => (hx.all r).congr (eq r),hx.cost.mono fun r _ p _ _ => (lp_ae p (eq r)).ge⟩

theorem raise (hx : FieldCost μ a x) (ha : a ≤ b) : FieldCost μ b x :=
  ⟨hx.all,hx.cost.raise ha⟩

theorem add (hx : FieldCost μ a x) (hy : FieldCost μ a y) :
    FieldCost μ a (fun r ω => x r ω + y r ω) :=
  ⟨fun r => (hx.all r).add (hy.all r),(hx.cost.add hy.cost).mono fun r _ p hp ht =>
    lpNorm_add_le (hx.all r p ht) (le_trans (by norm_num) hp)⟩

theorem sub (hx : FieldCost μ a x) (hy : FieldCost μ a y) :
    FieldCost μ a (fun r ω => x r ω - y r ω) :=
  ⟨fun r => (hx.all r).sub (hy.all r),(hx.cost.add hy.cost).mono fun r _ p hp ht =>
    lpNorm_sub_le (hx.all r p ht) (le_trans (by norm_num) hp)⟩

theorem scale (hx : FieldCost μ a x) (c : ℝ) :
    FieldCost μ a (fun r ω => c * x r ω) := by
  refine ⟨fun r p ht => (hx.all r p ht).const_smul c,
    (hx.cost.scale (abs_nonneg c)).mono fun r _ p _ _ => ?_⟩
  exact (lp_scalar p c (x r)).le

theorem neg (hx : FieldCost μ a x) : FieldCost μ a (fun r ω => -x r ω) := by
  simpa only [neg_one_mul] using hx.scale (-1)

theorem shift (hx : FieldCost μ a x) {σ : ℝ → Ω → Ω}
    (hσ : ∀ r, MeasurePreserving (σ r) μ μ) :
    FieldCost μ a (fun r ω => x r (σ r ω)) :=
  ⟨fun r => (hx.all r).shift (hσ r),hx.cost.mono fun r _ p _ _ =>
    (lp_shift p (hx.all r) (hσ r)).le⟩

end FieldCost

end QINilpotent.PaperI.Scaling
