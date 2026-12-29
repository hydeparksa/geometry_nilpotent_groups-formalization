module

public import QINilpotent.PaperI.AreaOscillation.Theorem
public import QINilpotent.PaperI.PowerTravel.Rays

/-! Fresh ray powers control one weak derivative. Only the additive increment and the moments on this ray are used. -/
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

omit [IsProbabilityMeasure μ] in
theorem ray_arm (r : Areas.Regular f) (h : RayPower e (fun x p => size p (f x)) X u) :
    ArmCost u (fun t : ℝ => f (e.exp (t • X))) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun R hR t ht => ⟨r.all _,b _ hR _ (by rw [abs_of_nonneg ht.1]; exact ht.2)⟩⟩

omit [IsProbabilityMeasure μ] in
theorem ray_oscillation (I : Letter e σ S X a) (r : Areas.Regular f)
    (hf : Scaling.Additive S f) (h : RayPower e (fun x p => size p (f x)) X u) :
    OscillationCost e X (a*u) (sample σ f) := by
  intro B _
  refine ((ray_arm r h).fresh I.nonneg I.spatial B (fun n g => σ.act n g)).congr ?_
  intro n p _
  rw [Areas.oscillation,along,sample,sample,map_mul,I.dilation,hf _ _,add_sub_cancel_left]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] (ρ : Measure L) (law : smoothLaw e)

theorem ray_derivative (I : Letter e σ S X a) (r : Areas.Regular f)
    (hf : Scaling.Additive S f) (h : RayPower e (fun x p => size p (f x)) X u)
    (hd : a*u < d) :
    High (Square μ) ρ
      (D law X (atHeight d (paired ν (sample σ f) (sample_cont σ r.continuous)))) := by
  have he := ((ray_oscillation I r hf h).weak ν law (sample_cont σ r.continuous)).strict ρ hd
  refine ⟨0,?_⟩
  have eq (w : Family e μ) : D law X (atHeight d w) = atHeight d (D law X w) := by
    funext n
    apply LinearMap.ext
    intro φ
    rw [D_apply,atHeight_apply,atHeight_apply,D_apply,smul_neg]
  rw [eq]
  exact he

end QINilpotent.PaperI.Areas
