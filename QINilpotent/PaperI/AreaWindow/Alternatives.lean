module

public import QINilpotent.PaperI.AreaWindow.Derivative

/-! The two alternatives in the affine estimate hold on equal and shorter arms and on arms with a window. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}

theorem ReturnWindow.short [IsProbabilityMeasure μ] (hx : PolyMoments μ x) (h : a < s) :
    ReturnWindow e S X a s x 0 0 := by
  refine ⟨hx,fun _ => HasLine.zero,?_,?_⟩
  · simp only [Pi.zero_apply,smul_zero]
    exact Squares.zero
  simp only [Pi.zero_apply,sub_zero]
  have hb : BoundedSeq μ (fun _ => ⇑x) :=
    ⟨fun _ => hx.all,_,⟨fun _ => lpNorm_nonneg,hx.cost⟩,fun _ _ _ _ => le_rfl⟩
  have hr : (2:ℝ)^(a-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h)
  refine (Square.of_decay (summable_geometric_of_lt_one (by positivity) hr)
    (fun _ => by positivity) hb).congr fun n => ?_
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm (a-s),Real.rpow_natCast_mul (by norm_num)]
  exact (Lp.coeFn_smul ((2^n:ℝ)^(a-s)) x).symm

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν] [SFinite ν] [IsMulRightInvariant ν]

namespace Letter

variable (I : Letter e σ S X a)
include I

theorem fixed (law : smoothLaw e) (hf : Continuous f) (h : Velocity e S X f x)
    (hx : PolyMoments μ x) :
    FixedDerivative ν σ I.strong law X (paired ν (normalised σ a f) (normalised_cont σ a hf)) := by
  refine ⟨x,hx,?_⟩
  rw [normalised_pair σ a hf]
  funext n
  exact LinearMap.ext (I.at_height ν law hf h n)

theorem split (law : smoothLaw e) (hf : Continuous f) (h : Velocity e S X f x)
    (k : ReturnWindow e S X a s x p d) :
    SplitDerivative ν σ I.strong law X (paired ν (normalised σ s f) (normalised_cont σ s hf)) := by
  refine ⟨_,_,k.primitive,k.residual,?_⟩
  rw [add_comm,← sub_eq_iff_eq_add,← map_sub,stationary,stationary,← paired_sub]
  exact paired_derivative law _ _ (I.window_derivative k h)

end Letter

end QINilpotent.PaperI.Areas
