module

public import QINilpotent.PaperI.NetRange.Size

/-! A single increasing allowance in the sense of tending to infinity, uniform in the whole range of scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ} [Fintype ι] [FiniteDimensional ℝ V]

theorem stretch_count {κ : ℝ} (hk : 0 < κ) {k : ℝ → ℕ} (h : Tendsto k atTop atTop) :
    ∃ n : ℝ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ R : ℝ in atTop,
      ∀ r : ℝ, R ≤ r → ∀ t : ℝ, 1 ≤ t → t ≤ r^κ →
        ∀ w : List V, Sized (n R) w → Fits (k R) (r^(1+κ)) (w.map (stretch f r t)) := by
  classical
  let ok (R : ℝ) (i : ℕ) := ∀ r : ℝ, R ≤ r → ∀ t : ℝ, 1 ≤ t → t ≤ r^κ →
    ∀ w : List V, Sized i w → Fits i (r^(1+κ)) (w.map (stretch f r t))
  have ev (i : ℕ) : ∀ᶠ R : ℝ in atTop, ok R i := by
    obtain ⟨A,hA⟩ := eventually_atTop.1 (stretch_fits f hk i)
    filter_upwards [eventually_ge_atTop A] with R hR r hr
    exact hA r (hR.trans hr)
  refine ⟨fun R => Nat.findGreatest (ok R) (k R),tendsto_atTop.2 fun i => ?_,?_⟩
  · filter_upwards [h.eventually (eventually_ge_atTop i),ev i] with R hR hi
    exact Nat.le_findGreatest (P := ok R) hR hi
  · filter_upwards [ev 0] with R hR r hr t ht htr w hw
    have hh := Nat.findGreatest_spec (P := ok R) (Nat.zero_le (k R)) hR r hr t ht htr w hw
    exact ⟨hh.1.trans (Nat.findGreatest_le _),hh.2⟩

end QINilpotent.PaperI.Geometry
