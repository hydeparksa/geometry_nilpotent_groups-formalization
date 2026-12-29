module

public import QINilpotent.PaperI.HessianGrowth.Triple
public import QINilpotent.PaperI.EstimateCharacter.Powers

/-! Integrate once by parts. The primitive and the remainder have different physical heights. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {Ω G L U : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {X Y : L} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {S : Action G (Hilbert μ)} {R : Potential S T} {A B : Coefficients Ω U}
variable {f g h : G → Ω → ℝ} [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] {σ : DyadicLaw G} {a b d : ℝ}
variable [IsTopologicalGroup G] [SFinite ν] [ν.IsMulRightInvariant]
variable [IsProbabilityMeasure μ] [MeasurableSpace L] (ρ : Measure L)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ρ]
    (I : Letter e σ S X a) (J : Letter e σ S Y b)

include H I in
theorem high_by_parts {r s : ℝ} (u : Varies μ f) (v : Varies μ g) (w : Varies μ h)
    (diff : ∀ x, Rate μ (fun t => f (x * e.exp (t • X))) (f x) (g x))
    (hf : Boxes μ σ r f) (hr : r < d)
    (hk : Boxes μ σ s (fun x ω => h x ω - g x ω)) (hs : s < d-a) :
    High (Square μ) ρ (observe ν σ e (d-a) w) := by
  have hh := (hf.high ν ρ (e := e) u hr).derivative (squareCosts μ) H X
  rw [observe_derivative ν σ (stratifiedLaw H) I u v diff] at hh
  rw [observe_add ν σ e _ (w.sub v) v w
    (fun _ => Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)]
  exact (hk.high ν ρ _ hs).add (squareCosts μ) hh

end QINilpotent.PaperI.Powers
