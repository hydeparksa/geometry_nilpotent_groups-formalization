module

public import QINilpotent.PaperI.HessianContinuity.Log
public import QINilpotent.PaperI.AreaWeak.ByParts

/-! Continuity in all moments tested on scalar rows, without a norm on the space of markings. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G U V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace G] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {f g : G → Ω → U} {h : G → Ω → V}

def Varies (μ : Measure Ω) (f : G → Ω → U) : Prop :=
  ∀ x, ∀ l : Dual ℝ U, Approaches μ (𝓝 x) (fun y ω => l (f y ω)) (fun ω => l (f x ω))

namespace Varies

theorem map (a : Varies μ f) (A : U →ₗ[ℝ] V) : Varies μ (fun x ω => A (f x ω)) :=
  fun x l => a x (l.comp A)

theorem comp (a : Varies μ f) {J : Type*} [TopologicalSpace J] {u : J → G}
    (hu : Continuous u) : Varies μ (fun t => f (u t)) :=
  fun t l => (a (u t) l).comp (hu.tendsto t)

theorem congr (a : Varies μ f) (e : ∀ x, f x =ᵐ[μ] g x) : Varies μ g :=
  fun x l => (a x l).congr (Eventually.of_forall fun y =>
    (e y).mono fun _ he => congrArg l he) ((e x).mono fun _ he => congrArg l he)

variable [IsProbabilityMeasure μ]

theorem fixed (u : U) : Varies μ (fun _ : G => fun _ => u) :=
  fun _ _ => .fixed (.const _)

theorem add (a : Varies μ f) (b : Varies μ g) :
    Varies μ (fun x ω => f x ω + g x ω) := by
  intro x l
  simp only [map_add]
  exact (a x l).add (b x l)

theorem sub (a : Varies μ f) (b : Varies μ g) :
    Varies μ (fun x ω => f x ω - g x ω) := by
  intro x l
  simp only [map_sub]
  exact (a x l).sub (b x l)

theorem smul {r : G → Ω → ℝ} (a : Varies μ r) (b : Varies μ f) :
    Varies μ (fun x ω => r x ω • f x ω) := by
  intro x l
  simp only [map_smul]
  exact (a x LinearMap.id).smul (b x l)

omit [IsProbabilityMeasure μ] in
theorem neg (a : Varies μ f) : Varies μ (fun x ω => -f x ω) := a.map (-LinearMap.id)

end Varies

end QINilpotent.PaperI.Powers
