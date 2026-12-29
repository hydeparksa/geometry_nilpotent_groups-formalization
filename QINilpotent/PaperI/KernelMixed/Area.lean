module

public import QINilpotent.PaperI.KernelPassive.Shared

/-! The differentiated entry needs only a fresh power on this one arm.
At height zero use replacement on the same pair of entries. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Kernels
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Loops Ordered
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : DyadicLaw G} {X : L} {S : Action G (Hilbert μ)}
    {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {R : Powers.Potential S T} {B : Coefficients Ω U}
    (I : Letter e σ S X 1) (E : Equations R e X B)
    {l m : Dual ℝ U} {s v h : ℝ}
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsHaarMeasure ν] [SFinite ν] [ν.IsMulRightInvariant]
    [ν.IsInvInvariant] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))
include I E t law hν

theorem mixed_area (hl : RowBound R e σ X 1 l s)
    (hm : RayPower e (fun g p => size p (R.row m g)) X v) (hh : 0 ≤ h)
    (lt : s+v < 1+h) : Paid e ν σ μ h
      (fun g ω => l (R.f g ω) * m (B.v (R.P.shift g ω))) := by
  refine ⟨_,area_cont (σ := σ) E l m,fun n g => area_ae E l m n g,?_⟩
  have x := E.speed_poly l
  have y := E.speed_poly m
  have fx := hl.fresh I E
  rw [div_one] at fx
  have fy : I.flow.Fresh v (E.speed m) := by
    obtain ⟨K,hK,k⟩ := hm
    refine ⟨K,hK,fun r hr b hb => ?_⟩
    dsimp only
    rw [← Returns.flow_value I (R.row_add m) (E.row_velocity m)]
    exact ⟨(R.regular m).all _,k r hr b ((abs_of_nonneg hb.1).le.trans hb.2)⟩
  rcases hh.eq_or_lt with rfl|hd
  · rw [add_zero] at lt
    obtain ⟨b,hb,hb'⟩ := exists_between (max_lt zero_lt_one lt)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have r := I.replacement x y (E.row_velocity l) hl.box fx fy
      (d := b) (w := b) (by rw [one_mul]; exact h₁.le)
      (one_mul b).le h₀ hb' h₁.le
    rw [atHeight_id]
    exact (stationary_tested t law hν I _ r (sub_neg.mpr hb')).high
  · obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (by linarith : 1 < 1+h) lt)
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have r := I.flow.area_cost x y fx fy h₀ h₁.le
    have z := I.area x.all y.all (E.row_velocity l) hl.box fy r
      (d := b) (by rw [one_mul]; exact h₁.le) (one_mul b).le
    exact (z.strict ν law _ (show b-1 < h by linarith) _).high

end Kernels

end QINilpotent.PaperI
