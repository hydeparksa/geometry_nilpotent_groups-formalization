module

public import QINilpotent.PaperI.KernelRectangle.Theorem

/-! The preceding sections give estimates above the infimum of each
regular row, together with the common upper bounds and measured costs. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Scaling Traces Ordered Loops Kernels
open scoped ENNReal

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] (A : Ordered.Diagonal T ι)
    {G : Type*} [Group G] [TopologicalSpace G] {D J : Subgroup G}
    {w : Dual ℝ U → G → ℝ≥0∞ → ℝ}

structure Inside (T : Triple U ℝ) (D J : Subgroup G)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) : Prop where
  rad : radical T = T.first
  rates : Rates T D J w
  result : FinalInner T D J w

noncomputable def sigma (A : Ordered.Diagonal T ι) (J : Subgroup G)
    (w : Dual ℝ U → G → ℝ≥0∞ → ℝ) (j : ι) := threshold (PowerOn J (w (A.x j)))

namespace Inside

variable (b : Inside T D J w)
include b

theorem on_D : Height (prices T D w) := by
  obtain ⟨_,h,_,p⟩ := b.rates.regular
  exact prices_height T D w h p

theorem on_J : Height (prices T J w) := by
  obtain ⟨_,h,_,p⟩ := b.rates.passive
  exact prices_height T J w h p

theorem x_visible (j : ι) : A.x j ∈ (radical T).dualAnnihilator := by
  rw [b.rad]
  exact A.x_annihilates j

theorem active (j : ι) {x : ℝ} (hx : 1/3 < x) : PowerOn D (w (A.x j)) x :=
  b.on_D.above (b.result.whole.trans_lt hx) _ (b.x_visible A j)

theorem passive (j : ι) {x : ℝ} (hx : 1/5 < x) : PowerOn J (w (A.x j)) x :=
  b.on_J.above (b.result.passive.trans_lt hx) _ (b.x_visible A j)

theorem measured (j : ι) {x : ℝ} (hx : 2/3 < x) : PowerOn J (w (A.p j)) x :=
  b.rates.measured _ (A.p_annihilates j) _ hx

theorem single (j : ι) : Height (PowerOn J (w (A.x j))) :=
  group_height zero_le_one (b.passive A j (by norm_num))

theorem nonneg (j : ι) : 0 ≤ sigma A J w j := (b.single A j).nonneg

theorem fifth (j : ι) : sigma A J w j ≤ 1/5 :=
  (row_le_regular _ _ _ b.on_J (b.x_visible A j)).trans b.result.passive

end Inside

end Exterior

end QINilpotent.PaperI
