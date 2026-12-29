module

public import QINilpotent.PaperI.AreaStationary.Transfer

/-! We measure the change in a line integral after moving its base point. The same cost controls every fresh split. -/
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

noncomputable def based (e : ExpChart G L) (X : L) (f : G → Hilbert μ) :=
  total (along e X f 1)

noncomputable def changeBase (e : ExpChart G L) (S : Action G (Hilbert μ)) (X : L)
    (f : G → Hilbert μ) (g : G) (t : ℝ) :=
  total (along e X f g) t - S.T g (based e X f t)

def IncomingCost (e : ExpChart G L) (σ : DyadicLaw G) (S : Action G (Hilbert μ))
    (X : L) (a d : ℝ) (f : G → Hilbert μ) :=
  ∀ B : Set G, IsCompact B → CostOn (B ×ˢ Icc (0:ℝ) 1) d
    (fun n p => changeBase e S X f (σ.act n p.1) ((2^n:ℝ)^a*p.2))

omit [IsProbabilityMeasure μ] in
theorem IncomingCost.raise (h : IncomingCost e σ S X a d f) (hd : d ≤ u) :
    IncomingCost e σ S X a u f := fun B hb => (h B hb).raise hd

omit [IsProbabilityMeasure μ] in
theorem Letter.based_defect [IsTopologicalGroup G] (I : Letter e σ S X a)
    (hc : Continuous f) (s t : ℝ) :
    I.flow.defect (based e X f) s t = changeBase e S X f (e.exp (s • X)) t := by
  have he : along e X f (e.exp (s • X)) = fun u => along e X f 1 (s+u) := by
    funext u
    rw [along,along,e.line,one_mul]
  have hi := line_cont e X hc 1
  rw [Flow.defect,changeBase,I.flow_apply,he,based]
  congr 1
  unfold total
  rw [intervalIntegral.integral_comp_add_left,add_zero,sub_eq_iff_eq_add',eq_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)

theorem BoxCost.based_unit [IsTopologicalGroup G] (h : BoxCost u (sample σ f))
    (hc : Continuous f) (e : ExpChart G L) (X : L) : UnitCost (based e X f) := by
  let path (t : ℝ) := e.exp (t • X)
  have hp : Continuous path := e.exp.continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨K,hK,b⟩ := h _ (isCompact_Icc.image hp : IsCompact (path '' Icc 0 1))
  refine UnitCost.total (A := along e X f 1) ?_ (line_cont e X hc 1)
  refine ⟨K,hK,fun t ht => ?_⟩
  simpa only [sample,along,one_mul,pow_zero,Real.one_rpow,mul_one,Nat.cast_zero,σ.zero] using!
    b 0 _ (mem_image_of_mem path ht)

end QINilpotent.PaperI.Areas
