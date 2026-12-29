module

public import QINilpotent.PaperI.WordPower.Action

/-! The remaining directions are the common kernel of the rows of strictly sublinear power. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G U : Type*} [Group G] [TopologicalSpace G] [AddCommGroup U] [Module ℝ U]
    {D J : Subgroup G} {w z : Dual ℝ U → G → ℝ≥0∞ → ℝ} {a : ℝ} {f : Dual ℝ U}
    {x : U} {B : Submodule ℝ U}

structure RowSize (D : Subgroup G) (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop where
  zero : ∀ g ∈ D, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w 0 g p = 0
  add : ∀ f l, ∀ g ∈ D, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w (f+l) g p ≤ w f g p + w l g p
  smul : ∀ (t : ℝ) f, ∀ g ∈ D, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
    w (t • f) g p = |t| * w f g p

def remaining (D : Subgroup G) (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Submodule ℝ U :=
  (Submodule.span ℝ {f | GainOn D (w f)}).dualCoannihilator

theorem mem_remaining : x ∈ remaining D w ↔ ∀ f, GainOn D (w f) → f x = 0 := by
  rw [remaining,Submodule.mem_dualCoannihilator]
  refine ⟨fun h f hf => h f (Submodule.subset_span hf),fun h f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => rfl
  | add y z _ _ h k => rw [LinearMap.add_apply,h,k,zero_add]
  | smul a y _ h => rw [LinearMap.smul_apply,h,smul_zero]

theorem remaining_mono (le : J ≤ D) : remaining J w ≤ remaining D w :=
  fun _ hx => mem_remaining.mpr fun f hf => mem_remaining.mp hx f (hf.restrict le)

theorem remaining_le (h : ∀ f, GainOn J (z f) → GainOn D (w f)) :
    remaining D w ≤ remaining J z :=
  fun _ hx => mem_remaining.mpr fun f hf => mem_remaining.mp hx f (h f hf)

theorem remaining_zero (h : GainOn D (w f)) : remaining D w ≤ LinearMap.ker f :=
  fun _ hx => LinearMap.mem_ker.mpr (mem_remaining.mp hx f h)

omit [TopologicalSpace G] in
theorem RowSize.restrict (h : RowSize D w) (le : J ≤ D) : RowSize J w :=
  ⟨fun g hg => h.zero g (le hg),fun f l g hg => h.add f l g (le hg),
   fun t f g hg => h.smul t f g (le hg)⟩

end QINilpotent.PaperI.Scaling
