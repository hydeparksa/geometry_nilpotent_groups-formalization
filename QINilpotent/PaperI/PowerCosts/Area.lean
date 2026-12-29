module

public import QINilpotent.PaperI.PowerCosts.Fresh

/-! A strict sum of the two costs suffices even when the arm length ties. In that case subtract a stationary field before estimating the primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {X : L} {a s v w d : ℝ} {T : Triple U ℝ} {R : Potential S T}
    {B : Coefficients Ω U} (I : Letter e σ S X a) (E : Equations R e X B)
    {l m p : Dual ℝ U}
variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include I E t law hν

theorem RowBound.area (hl : RowBound R e σ X a l s) (hm : RowBound R e σ X a m v)
    (ha : 0 < a) (le : a ≤ d) (lt : s+v < d) :
    Paid e ν σ μ (d-a)
      (fun g ω => l (R.f g ω) * m (B.v (R.P.shift g ω))) := by
  refine ⟨_,area_cont (σ := σ) E l m,fun n g => area_ae E l m n g,?_⟩
  have x := E.speed_poly l
  have y := E.speed_poly m
  have fx := hl.fresh I E
  have fy := hm.fresh I E
  rcases le.eq_or_lt with rfl|hd
  · obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha lt)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have r := I.replacement x y (E.row_velocity l) hl.box fx fy
      (d := b) (w := b/a) (by rw [mul_div_cancel₀ _ ha.ne']; exact h₁.le)
      (mul_div_cancel₀ b ha.ne').le (div_pos h₀ ha) ((div_lt_one ha).mpr hb')
      (by rw [← add_div]; exact div_le_div_of_nonneg_right h₁.le ha.le)
    rw [sub_self,atHeight_id]
    exact (stationary_tested t law hν I _ r (sub_neg.mpr hb')).high
  · obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hd lt)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have r := I.flow.area_cost x y fx fy ((one_lt_div ha).mpr h₀)
      (by rw [← add_div]; exact div_le_div_of_nonneg_right h₁.le ha.le)
    have h := I.area x.all y.all (E.row_velocity l) hl.box fy r
      (d := b) (by rw [mul_div_cancel₀ _ ha.ne']; exact h₁.le) (mul_div_cancel₀ _ ha.ne').le
    exact (h.strict ν law _ (sub_lt_sub_right hb' a) _).high

end QINilpotent.PaperI.Powers
