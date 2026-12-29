module

public import QINilpotent.PaperI.UpperCorrection.Common
public import QINilpotent.PaperI.UpperCorrection.Linear

/-! The drift is subtracted on the right interval in the change-of-base identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace
open Loops

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {A : Diagonal T ι}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {S : Action G (Hilbert μ)}
    {R : Potential S T} {B : Coefficients Ω U} {β : ι → Hilbert μ} {s : ℝ}
    [IsProbabilityMeasure μ] [IsTopologicalGroup G] [FiniteDimensional ℝ U]
variable (h : Equations R e Y B) (hy : B.i ∈ T.common)
    (zero : ∀ x ∈ T.first, ∀ g, R.k x g =ᵐ[μ] 0)
variable (D : Slopes R A e Y s β)
include D

noncomputable def adjustedDensity (A : Diagonal T ι) (h : Equations R e Y B) (β : ι → Hilbert μ)
    (g : G) := E A.coordinates h g - adjustment R A β g

omit [IsTopologicalGroup G] in
theorem Slopes.continuous : Continuous (adjustedDensity A h β) :=
  (density_varies A.coordinates h).continuous.sub D.regular.continuous

include hy zero in
theorem Slopes.difference (g : G) (t : ℝ) :
    changeBase e S Y (adjustedDensity A h β) g t =
      (endpoint_varies R g).field (g * e.exp (t • Y)) +
      ∑ j, product (R.row (A.x j) g)
        (S.T g ((R.second (A.e j)).field (e.exp (t • Y)) - t • β j)) := by
  have hc : Continuous (E A.coordinates h) := (density_varies A.coordinates h).continuous
  unfold adjustedDensity
  rw [change_sub hc D.regular.continuous,change_additive D.regular.continuous D.additive,
    active_sum h hy zero,adjustment,Finset.smul_sum,add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ := (R.regular (A.x j)).all g
  have h₂ := R.P.all g ((R.second (A.e j)).regular.all (e.exp (t • Y)))
  have h₃ : All (β j) := (D.poly j).all
  rw [map_sub,map_smul (S.T g) _ _,D.fixed,product_sub h₁ h₂ (h₃.smul _),
    product_smul h₁ h₃,product_comm (β j)]

end QINilpotent.PaperI.Upper
