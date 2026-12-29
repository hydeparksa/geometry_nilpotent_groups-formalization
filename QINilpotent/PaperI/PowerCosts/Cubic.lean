module

public import QINilpotent.PaperI.PowerCosts.Area

/-! All contributions from the incoming point fit the same strict cubic bound. Only the two undifferentiated entries incur an extra length cost. -/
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
    (ν : Measure G) [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (law : smoothLaw e)

include I E law
theorem RowBound.cubic (hl : RowBound R e σ X a l s) (hm : RowBound R e σ X a m v)
    (hp : RowBound R e σ X a p w) (ha : 0 < a) (le : a < d)
    (hs : s + a < d) (hv : v + a < d) (lt : s+v+w < d) :
    Paid e ν σ μ (d-a) (fun g ω =>
      l (R.f g ω) * (m (R.f g ω) * p (B.v (R.P.shift g ω)))) := by
  have hc (n : ℕ) := (((R.regular l).comp (σ.cont (n:ℤ))).product
    (((R.regular m).comp (σ.cont (n:ℤ))).product
      (shifted_regular σ R.P R.strong (E.speed_poly p).all n))).continuous
  refine ⟨_,hc,fun n g => ?_,?_⟩
  · have z := R.P.all (σ.act n g) (E.speed_poly p).all
    exact (product_ae ((R.regular l).all _)
      (product_all ((R.regular m).all _) z)).trans
        ((R.row_ae l _).mul (area_ae E m p n g))
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (max_lt le hs) (max_lt hv lt))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp h₁
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h₂
  have x := E.speed_poly l
  have y := E.speed_poly m
  have z := E.speed_poly p
  have fx := hl.fresh I E
  have fy := hm.fresh I E
  have fz := hp.fresh I E
  have A := I.flow.area_cost y z fy fz ((one_lt_div ha).mpr (show a < b-s by linarith))
    (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le)
  have B' := I.flow.area_cost x z fx fz ((one_lt_div ha).mpr (show a < b-v by linarith))
    (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le)
  have C := I.flow.cubic_cost x y z fx fy fz ((one_lt_div ha).mpr h₀)
    (by rw [← add_div,← add_div]; exact div_le_div_of_nonneg_right h₃.le ha.le)
    (by
      rw [← lt_sub_iff_add_lt',max_lt_iff]
      rw [div_sub_one ha.ne']
      exact ⟨(div_lt_div_iff_of_pos_right ha).mpr (by linarith),
        (div_lt_div_iff_of_pos_right ha).mpr (by linarith)⟩)
  have r := I.cubic x.all y.all z.all (E.row_velocity l) (E.row_velocity m)
    hl.box hm.box fz A B' C (d := b) (mul_div_cancel₀ _ ha.ne').le
    (by rw [mul_div_cancel₀ _ ha.ne']; linarith)
    (by rw [mul_div_cancel₀ _ ha.ne']; linarith)
    (by rw [mul_div_cancel₀ _ ha.ne']; exact h₃.le)
  exact (r.strict ν law _ (sub_lt_sub_right hb' a) _).high

end QINilpotent.PaperI.Powers
