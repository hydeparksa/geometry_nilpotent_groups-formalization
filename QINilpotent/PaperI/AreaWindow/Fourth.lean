module

public import QINilpotent.PaperI.AreaWindow.Basic

/-! A continuous derivative in all finite moments differentiates products in the Hilbert space. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


variable [IsProbabilityMeasure μ]
    {f g h k : ℝ → Hilbert μ}

theorem derivative_fourth (hf : All (f 0)) (hr : Regular h)
    (hd : ∀ t : ℝ, HasDerivAt f (h t) t) :
    HasDerivAt (fun t => fourth (f t)) (fourth (h 0)) 0 := by
  let V (t : ℝ) := fourth (f 0) + ∫ u in (0:ℝ)..t, fourth (h u)
  have he (t : ℝ) : embed (V t) = f t := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hd s) (hr.continuous.intervalIntegrable _ _)
    have h4 := hr.fourth_cont.intervalIntegrable (μ := volume) 0 t
    rw [show V t = _ from rfl,map_add,embed_fourth hf,← embed.intervalIntegral_comp_comm h4]
    simp only [fun s => embed_fourth (hr.all s),hi,add_sub_cancel]
  have eq : (fun t => fourth (f t)) = V :=
    funext fun t => by rw [← he t,fourth_embed]
  rw [eq]
  have hh := hr.fourth_cont
  exact (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 0)
    hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add _

theorem derivative_product (hf : All (f 0)) (hg : All (g 0))
    (hr : Regular h) (hs : Regular k)
    (df : ∀ t : ℝ, HasDerivAt f (h t) t) (dg : ∀ t : ℝ, HasDerivAt g (k t) t) :
    HasDerivAt (fun t => product (f t) (g t))
      (product (h 0) (g 0) + product (f 0) (k 0)) 0 :=
  (times.hasFDerivAt.comp_hasDerivAt _ (derivative_fourth hf hr df)).clm_apply
    (derivative_fourth hg hs dg)

variable {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {X : L}
    {u v w z : G → Hilbert μ}

theorem line_product (hu : ∀ g, All (u g)) (hv : ∀ g, All (v g))
    (hw : Regular w) (hz : Regular z)
    (du : ∀ g, HasDerivAt (fun t : ℝ => u (g * e.exp (t • X))) (w g) 0)
    (dv : ∀ g, HasDerivAt (fun t : ℝ => v (g * e.exp (t • X))) (z g) 0) (g : G) :
    HasDerivAt (fun t : ℝ => product (u (g * e.exp (t • X))) (v (g * e.exp (t • X))))
      (product (w g) (v g) + product (u g) (z g)) 0 := by
  have hc : Continuous (fun t : ℝ => g * e.exp (t • X)) :=
    continuous_const.mul (e.exp.continuous.comp (continuous_id.smul continuous_const))
  simpa only [along,zero_smul,e.zero,mul_one] using
    derivative_product (f := along e X u g) (g := along e X v g) (hu _) (hv _)
      (hw.comp hc) (hz.comp hc) (line_derivative du g) (line_derivative dv g)

end QINilpotent.PaperI.Areas
