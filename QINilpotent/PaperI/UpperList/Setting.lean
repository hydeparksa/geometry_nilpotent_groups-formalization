module

public import QINilpotent.PaperI.LoopList.Free
public import QINilpotent.PaperI.OrderedHidden.Theorem
public import QINilpotent.PaperI.ClassPairs.Section

/-! The equations of §14 with the first lifts as reference. Only the free comparison is used, including for the second readings. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [AddCommGroup U] [Module ℝ U]

structure Comparison (S : Action G (Hilbert μ)) (e : ExpChart G L) (w : ι → L)
    (m : ι → U) (T : Triple U ℝ) (τ : U →ₗ[ℝ] Dual ℝ U)
    (u : Dual ℝ U → G → Hilbert μ) extends System S e w m T u where
  marking : Loops.Marking R e w m
  skew : ∀ x y, τ x y = -τ y x
  terms : ∀ j, Loops.SplitLinear μ T (B j) 0 τ
  passive : ∀ g, ∀ᵐ ω ∂μ, ∃ l : Dual ℝ U,
    (∀ i, R.k i g ω = l i) ∧ (∀ i ∈ T.first, l i = 0)

variable {S : Action G (Hilbert μ)} {e : ExpChart G L} {w : ι → L} {m : ι → U}
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} {u : Dual ℝ U → G → Hilbert μ}
    (sys : Comparison S e w m T τ u)

theorem Comparison.k_zero {i : U} (hi : i ∈ T.first) (g : G) : sys.R.k i g =ᵐ[μ] 0 := by
  filter_upwards [sys.passive g] with ω hw
  obtain ⟨l,hl,hk⟩ := hw
  exact (hl i).trans (hk i hi)

end QINilpotent.PaperI.Upper
