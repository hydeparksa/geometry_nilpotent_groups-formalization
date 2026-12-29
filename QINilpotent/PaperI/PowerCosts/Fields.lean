module

public import QINilpotent.PaperI.PowerMeasured.Output
public import QINilpotent.PaperI.AreaStationary.Transfer
public import QINilpotent.PaperI.AreaLetter.Products
public import QINilpotent.PaperI.AreaHigh.Theorem
public import QINilpotent.PaperI.AreaWindow.Alternatives

/-! High estimates for a density given almost everywhere at each group element. This formulation allows the scalar summands of the measured tensor to be estimated separately. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]
    {d d' : ℝ} {F K : G → Ω → ℝ}

def Paid (e : ExpChart G L) (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    (σ : DyadicLaw G) (μ : Measure Ω) (d : ℝ) (F : G → Ω → ℝ) : Prop :=
  ∃ A : ℕ → G → Hilbert μ, ∃ hc : ∀ n, Continuous (A n),
    (∀ n g, ⇑(A n g) =ᵐ[μ] F (σ.act n g)) ∧
    High (e := e) (Square μ) (ν.map e.exp.symm) (atHeight d (paired ν A hc))

namespace Paid

theorem observe_high (h : Paid e ν σ μ d F) (v : Varies μ F) :
    High (Square μ) (ν.map e.exp.symm) (observe ν σ e d v) := by
  obtain ⟨A,hc,he,ha⟩ := h
  have E : paired (e := e) ν A hc = paired ν (sample σ v.field) (sample_cont σ v.continuous) :=
    paired_congr fun n g => Lp.ext ((he n g).trans (v.ae _).symm)
  rw [E] at ha
  exact ha

theorem congr (h : Paid e ν σ μ d F) (he : ∀ g ω, F g ω = K g ω) :
    Paid e ν σ μ d K := (funext fun g => funext (he g)) ▸ h

theorem zero : Paid e ν σ μ d (fun _ _ => 0) := by
  refine ⟨fun _ _ => 0,fun _ => continuous_const,fun _ _ => Lp.coeFn_zero _ _ _,?_⟩
  rw [paired_zero,show atHeight d (0 : Estimates.Family e μ) = 0 from map_zero (heightMap _ _ _)]
  exact High.zero (squareCosts μ) _

theorem add (h : Paid e ν σ μ d F) (k : Paid e ν σ μ d K) :
    Paid e ν σ μ d (fun g ω => F g ω + K g ω) := by
  obtain ⟨A,hc,he,ha⟩ := h
  obtain ⟨B,hb,hf,hk⟩ := k
  refine ⟨fun n g => A n g + B n g,fun n => (hc n).add (hb n),
    fun n g => (Lp.coeFn_add _ _).trans ((he n g).add (hf n g)),?_⟩
  rw [paired_add hc hb,atHeight_add]
  exact ha.add (squareCosts μ) hk

theorem mul (h : Paid e ν σ μ d F) (r : ℝ) :
    Paid e ν σ μ d (fun g ω => r * F g ω) := by
  obtain ⟨A,hc,he,ha⟩ := h
  refine ⟨fun n g => r • A n g,fun n => (hc n).const_smul r,fun n g => ?_,?_⟩
  · filter_upwards [Lp.coeFn_smul r (A n g),he n g] with ω a b
    rw [a,Pi.smul_apply,b,smul_eq_mul]
  · have eq := paired_smul (ν := ν) (e := e) hc (fun _ => r)
    erw [eq]
    change High (Square μ) _ (atHeight d (r • paired (e := e) ν A hc))
    rw [atHeight_smul]
    exact ha.smul (squareCosts μ) r

end Paid

end QINilpotent.PaperI.Powers
