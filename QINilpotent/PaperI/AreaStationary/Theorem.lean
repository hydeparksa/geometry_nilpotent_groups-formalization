module

public import QINilpotent.PaperI.AreaStationary.Growth

/-! Stationary replacement and the high square bound from a strict estimate for changing base point. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {a d u v w r s l m : ℝ} {S : Action G (Hilbert μ)} {σ : DyadicLaw G}
    {x y z : Hilbert μ} {f k : G → Hilbert μ}
    [IsProbabilityMeasure μ] {F : ℕ → G → Hilbert μ}
namespace IncomingCost

variable [IsTopologicalGroup G] (h : IncomingCost e σ S X a d f)
    (I : Letter e σ S X a) (hc : Continuous f) (hf : BoxCost u (sample σ f))

include h I hc hf

theorem replacement (hd : 0 < d) (he : d < a) :
    ∃ H : Hilbert μ, PolyMoments μ H ∧ LineCost e X (d-a)
      (fun n g => sample σ f n g - shifted σ S H n g) := by
  have ha := hd.trans he
  have cb : Continuous (based e X f) :=
    (total_along e X hc).comp (continuous_const.prodMk continuous_id)
  obtain ⟨H,hH,hA⟩ :=
    (h.split I hc ha (div_nonneg hd.le ha.le) (le_of_eq (mul_div_cancel₀ d ha.ne').symm)).replacement
      (hf.based_unit hc e X) cb.aestronglyMeasurable (div_pos hd ha) ((div_lt_one ha).mpr he)
  let A (n : ℕ) (g : G) (s : ℝ) :=
    along e X f (σ.act n g) s - S.T (σ.act n g) (I.flow.T s H)
  refine ⟨H,hH,LineCost.of_profile (A := A) (fun n g t => ?_) (fun B hB => ?_)⟩
  · rw [I.orbit,sample,map_mul,I.dilation]
    rfl
  have hb := (hA.fresh I.nonneg I.spatial B
    (fun n g => σ.act n g)).raise (d := d) (le_of_eq (mul_div_cancel₀ d ha.ne'))
  refine ((h B hB).add hb).congr fun n p _ => ?_
  have hi := I.flow.continuous H
  have hj := (S.T (σ.act n p.1)).continuous.comp hi
  unfold A changeBase total
  erw [intervalIntegral.integral_sub ((line_cont e X hc _).intervalIntegrable _ _)
    (hj.intervalIntegrable _ _),(S.T _).intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
  rw [map_sub]
  unfold Flow.primitive
  abel

end IncomingCost
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]
    [IsInvInvariant ν] [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {C q : ℝ} (t : Shrinks σ e C q) (law : smoothLaw e)
    (hν : IsAddHaarMeasure (ν.map e.exp.symm))

include t law hν in
theorem IncomingCost.tested (h : IncomingCost e σ S X a d f)
    (I : Letter e σ S X a) (hc : Continuous f) (hf : BoxCost u (sample σ f))
    (hd : 0 < d) (he : d < a) :
    Tested (e := e) (Square μ) (ν.map e.exp.symm) 1
      (paired ν (sample σ f) (sample_cont σ hc)) :=
  stationary_tested t law hν I _ (h.replacement I hc hf hd he) (sub_neg.mpr he)

end QINilpotent.PaperI.Areas
