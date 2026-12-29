module

public import QINilpotent.PaperI.TangentHull.Data

/-! Paper I, §2. Every quasi-isometry produces a smooth representative at bounded distance and a regular ergodic hull with bounds in all left frames. -/
@[expose] public section
namespace QINilpotent.PaperI.Main
open Module Set
open Scaling MeasureTheory PaperII.Weak
open scoped ContDiff Manifold
open Bundle Manifold
open Cuts Mark Filter Topology
open scoped RealInnerProductSpace ENNReal

universe u v w
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
variable [IsRiemannianManifold 𝓘(ℝ,E) G] [IsRiemannianManifold 𝓘(ℝ,F) H]
    [IsIsometricSMul G G] [IsIsometricSMul H H]

include E F in
theorem regular_hull {f : G → H} {K c : ℝ} (h : QuasiIsometry K c f) :
    ∃ (s : G → H) (C : ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ s ∧ (∀ x, dist (f x) (s x) ≤ C) ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (T : SmoothHull μ E F G H),
      range T.map = closure (range (Geometry.rebased s)) ∧ IsCompact (range T.map) ∧
      Hull.Family.SmoothLimits (A).chart (B).chart (range T.map) ∧
      Hull.UniformFrames (A).chart (B).chart T.map ∧
      ∀ o x, Hull.frame (A).chart (B).chart (T.map o) 0 0 x = T.theta (T.shift.act x o) := by
  obtain ⟨s,C,p,q,X,mX,ν,hν,Q,w,k,l,g,b,j⟩ := riemannian_hull A B h
  have eq (o : X) : velocity E F (Q.map o) = Q.jet o := by
    ext x
    exact (velocity_line (g o) (Q.based o) x).unique (Q.at_zero o x)
  let T : SmoothHull ν E F G H := {
    shift := Q.shift
    map := Q.map
    joint := Q.joint
    based := Q.based
    cocycle := Q.cocycle
    metric := Q.metric
    smooth := g
    bound := by simp_rw [eq]; exact Q.bounded }
  exact ⟨s,C,p,q,X,mX,ν,hν,T,w,k,l,b,fun o x =>
    (j o x).trans (eq (Q.shift.act x o)).symm⟩

end QINilpotent.PaperI.Main
