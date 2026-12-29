module

public import QINilpotent.PaperI.TangentExp.Bracket
public import QINilpotent.PaperI.TangentExp.Velocity
public import QINilpotent.PaperI.AuditCuts.Theorem
public import QINilpotent.PaperI.AuditGauge.Theorem

/-! The regular ergodic hull in the introduction. For marked rigidity it suffices to bound the ordinary differential at the identity uniformly over the samples. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal

universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {G H : Type*} [Group G] [MetricSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [Group H] [MetricSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ,F) ∞ H]
    [SimplyConnectedSpace G] [SimplyConnectedSpace H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)]
    [Group.IsNilpotent G] [Group.IsNilpotent H]

local notation "𝔤" => TangentSpace 𝓘(ℝ,E) (1:G)
local notation "𝔥" => TangentSpace 𝓘(ℝ,F) (1:H)
local notation "A" => exponentialAtOne E G
local notation "B" => exponentialAtOne F H
attribute [local instance] SmoothExp.Origin.smooth_three

structure SmoothHull (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E F G H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G] [MetricSpace G] [ChartedSpace E G]
    [Group H] [MetricSpace H] [ChartedSpace F H]
    [RiemannianBundle (fun x : G => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun x : H => TangentSpace 𝓘(ℝ,F) x)] where
  shift : Hull.Shift μ G
  map : Ω → G → H
  joint : let _ := borel G
          let _ := borel H
          Measurable (fun z : G × Ω => map z.2 z.1)
  based : ∀ o, map o 1 = 1
  cocycle : ∀ o g k, map o (g*k) = map o g * map (shift.act g o) k
  metric : ∃ K c, ∀ o, QuasiIsometry K c (map o)
  smooth : ∀ o, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (map o)
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ‖velocity E F (map o)‖ ≤ C

namespace SmoothHull

variable (T : SmoothHull μ E F G H)

noncomputable def theta (o : Ω) : 𝔤 →L[ℝ] 𝔥 := velocity E F (T.map o)

noncomputable def regular : Hull.RegularHull μ (A).chart (B).chart where
  shift := T.shift
  map := T.map
  joint := T.joint
  based := T.based
  cocycle := T.cocycle
  metric := T.metric
  jet := T.theta
  at_zero o := velocity_line (T.smooth o) (T.based o)
  bounded := T.bound

theorem along (o : Ω) (x : 𝔤) :
    HasDerivAt (fun t : ℝ => (B).exp.symm (T.map o ((A).exp (t • x)))) (T.theta o x) 0 :=
  T.regular.at_zero o x

end SmoothHull

end QINilpotent.PaperI.Main
