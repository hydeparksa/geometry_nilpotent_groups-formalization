module

public import QINilpotent.PaperI.AreaOscillation.Pair

/-! The weak unit derivative costs only the fresh oscillation, including on an arbitrary list. -/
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

def OscillationCost (e : ExpChart G L) (X : L) (u : ℝ) (F : ℕ → G → Hilbert μ) :=
  ∀ B : Set G, IsCompact B → CostOn (B ×ˢ Icc (0:ℝ) 1) u
    (fun n p => oscillation e X (F n) p.1 p.2)

theorem Letter.oscillation (I : Letter e σ S X a) (hf : Velocity e S X f x)
    (fx : I.flow.Fresh u x) : OscillationCost e X (a*u) (sample σ f) := by
  intro B _
  refine (fx.fresh I.nonneg I.spatial B (fun n g => σ.act n g)).congr (fun n p _ => ?_)
  rw [Areas.oscillation,along,I.profile hf,incoming,add_sub_cancel_left]

variable [IsProbabilityMeasure μ] [IsTopologicalGroup G] {F : ℕ → G → Hilbert μ}
variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulRightInvariant]

theorem OscillationCost.weak (h : OscillationCost e X u F) (law : smoothLaw e)
    (hf : ∀ n, Continuous (F n)) : WeakCost u (D law X (paired ν F hf)) := by
  intro K hK
  have hk := strip_compact e X hK
  obtain ⟨J,hJ,hb⟩ := h _ hk
  obtain ⟨C,hC,hd⟩ := field_size law hK 0 X
  refine ⟨1,_,fun n => ∫ g in strip e X K, boundaryMajor C (oscillation e X (F n)) g ∂ν,
    hJ.scale (show 0 ≤ ν.real (strip e X K)*(1+C) by positivity),fun n => ?_,?_⟩
  · have hh (g : G) (hg : g ∈ strip e X K) :=
      boundary_bound (b := oscillation e X (F n)) g hC.le
        ((line_cont e X (hf n) g).sub continuous_const) (fun t ht => hb n (g,t) ⟨hg,ht⟩)
    refine (Bound.setIntegral hk.measurableSet hk.measure_lt_top.ne
      ((boundaryMajor_cont C (oscillation_cont e X (hf n))).continuousOn.integrableOn_compact hk)
      ?_ hh).mono (fun _ => le_of_eq (by ring))
    exact fun p => mul_nonneg (by positivity) (mul_nonneg (hJ.nonneg p) (by positivity))
  · intro φ hs ha n
    rw [D_apply]
    exact oscillation_major ν law (hf n) hK hs ha (by simpa using hd hs ha)

end QINilpotent.PaperI.Areas
