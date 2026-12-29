module

public import QINilpotent.PaperI.HessianGrowth.Boxes

/-! The stationary coefficients have cost zero in every fixed scalar coordinate. -/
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
variable {σ : DyadicLaw G} {a b d : ℝ} {f g : G → Ω → U}
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {z : G → Ω → V}

namespace Boxes

theorem shift {w : Ω → U} (P : Spatial S)
    (h : ∀ l : Dual ℝ U, PolyMoments μ (fun ω => l (w ω))) :
    Boxes μ σ 0 (fun x ω => w (P.shift x ω)) := by
  intro C _ l
  let m := h l
  refine ⟨fun _ => m.all.shift (P.mp _),_,⟨fun _ => lpNorm_nonneg,m.cost⟩,
    fun i r _ _ p _ _ => ?_⟩
  rw [Real.rpow_zero,mul_one]
  exact (lp_shift p m.all (P.mp _)).le

theorem real {w : Ω → ℝ} (P : Spatial S) (h : PolyMoments μ w) :
    Boxes μ σ 0 (fun x ω => w (P.shift x ω)) :=
  shift P fun l => h.linear l

theorem fixed [IsProbabilityMeasure μ] (u : U) : Boxes μ σ 0 (fun _ _ => u) := by
  intro C _ l
  have m := PolyMoments.const (μ := μ) (l u)
  refine ⟨fun _ => m.all,_,⟨fun _ => lpNorm_nonneg,m.cost⟩,fun i r _ _ p _ _ => ?_⟩
  rw [Real.rpow_zero,mul_one]
end Boxes

namespace Equations

theorem speed_cost (h : Equations R e X A) :
    Boxes μ σ 0 (fun x ω => A.v (R.P.shift x ω)) :=
  .shift R.P h.velocity

theorem linear_cost [FiniteDimensional ℝ U] (h : Equations R e X A) :
    Boxes μ σ 0 (fun x ω => A.l (R.P.shift x ω)) := by
  apply Boxes.shift R.P
  intro l
  obtain ⟨v,rfl⟩ := (evalEquiv ℝ U).surjective l
  exact h.linear v

theorem affine_cost [FiniteDimensional ℝ U] (h : Equations R e X A)
    (hf : Boxes μ σ a R.f) (ha : 0 ≤ a) : Boxes μ σ a (fun x ω =>
      A.c (R.P.shift x ω) + A.l (R.P.shift x ω) (R.f x ω)) := by
  refine ((Boxes.real R.P h.fixed).raise ha).add ?_
  have h' := h.linear_cost.bilinear hf (LinearMap.id : Dual ℝ U →ₗ[ℝ] Dual ℝ U)
  rw [zero_add] at h'
  exact h'

end Equations

end QINilpotent.PaperI.Powers
