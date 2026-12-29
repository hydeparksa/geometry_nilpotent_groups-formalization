module

public import QINilpotent.PaperI.LoopEquations.Paid

/-! An ordered area has one incoming bound. The second row only needs its fresh bound on the chosen flow. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {A B : Coefficients Ω U}
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
variable {σ : DyadicLaw G} {a b d u v s : ℝ} (I : Letter e σ S X a)
    (h : Equations R e X A) {y : Dual ℝ U} {τ : U →ₗ[ℝ] Dual ℝ U}
    (j : SplitLinear μ T A y τ)
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

variable {l m : Dual ℝ U}

include I h t law hν
omit [FiniteDimensional ℝ U] in
theorem paid_area (hl : RowBound R e σ X a l s)
    (hm : RayPower e (fun g p => size p (R.row m g)) X (v/a))
    (ha : 0 < a) (le : a ≤ d) (lt : s+v < d) :
    Paid e ν σ μ (d-a)
      (fun g ω => l (R.f g ω) * m (A.v (R.P.shift g ω))) := by
  refine ⟨_,area_cont (σ := σ) h l m,fun n g => area_ae h l m n g,?_⟩
  have x := h.speed_poly l
  have y := h.speed_poly m
  have fx := hl.fresh I h
  have fy : I.flow.Fresh (v/a) (h.speed m) := by
    obtain ⟨K,hK,k⟩ := hm
    refine ⟨K,hK,fun r hr t ht => ?_⟩
    dsimp only
    rw [← Returns.flow_value I (R.row_add m) (h.row_velocity m)]
    exact ⟨(R.regular m).all _,k r hr t ((abs_of_nonneg ht.1).le.trans ht.2)⟩
  rcases le.eq_or_lt with rfl|hd
  · obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha lt)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have r := I.replacement x y (h.row_velocity l) hl.box fx fy
      (d := b) (w := b/a) (by rw [mul_div_cancel₀ _ ha.ne']; exact h₁.le)
      (mul_div_cancel₀ b ha.ne').le (div_pos h₀ ha) ((div_lt_one ha).mpr hb')
      (by rw [← add_div]; exact div_le_div_of_nonneg_right h₁.le ha.le)
    rw [sub_self,atHeight_id]
    exact (stationary_tested t law hν I _ r (sub_neg.mpr hb')).high
  · obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hd lt)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have r := I.flow.area_cost x y fx fy ((one_lt_div ha).mpr h₀)
      (by rw [← add_div]; exact div_le_div_of_nonneg_right h₁.le ha.le)
    have z := I.area x.all y.all (h.row_velocity l) hl.box fy r
      (d := b) (by rw [mul_div_cancel₀ _ ha.ne']; exact h₁.le) (mul_div_cancel₀ _ ha.ne').le
    exact (z.strict ν law _ (sub_lt_sub_right hb' a) _).high

end QINilpotent.PaperI.Loops
