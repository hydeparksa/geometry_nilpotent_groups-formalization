module

public import QINilpotent.PaperI.HessianMoment.Principal

/-! A single passage from an incoming point along a flow, with the fresh velocity at the shifted origin. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Submodule ℝ M} {U : Type*} [AddCommGroup U] [Module ℝ U]

structure Passage (d : ExpChart H M) (μ : Measure Ω) (N : Submodule ℝ M) where
  a : M
  b : Ω → M
  Y : M
  Z : Ω → M
  fresh : ℝ → Ω → M
  ref : ℝ → M
  actual : ℝ → Ω → M
  ha : a ∈ N
  hb : HasMoments μ b ∧ ∀ᵐ ω ∂μ, b ω ∈ N
  hY : Y ∈ N
  hZ : ∀ᵐ ω ∂μ, Z ω ∈ N
  inside : ∀ t, ∀ᵐ ω ∂μ, fresh t ω ∈ N
  velocity : Rate μ fresh (fun _ => 0) Z
  mark : ∀ t, ref t = d.product (a,t • Y)
  rule : ∀ t, actual t =ᵐ[μ] fun ω => d.product (b ω,fresh t ω)

variable [IsProbabilityMeasure μ] {D : CentralFiltration d m} (Q : Split D)
    {p : M →ₗ[ℝ] U} {q : Dual ℝ M} {B : U →ₗ[ℝ] Dual ℝ U}
    (h : LayerPair d N p q B) (r : Passage d μ N)

include h Q in
theorem Passage.rate (s : U →ₗ[ℝ] M) :
    Rate μ (fun t ω => comparison d (s.comp p) (r.ref t) (r.actual t ω))
      (fun ω => comparison d (s.comp p) r.a (r.b ω))
      (fun ω => tangent d (comparison d (s.comp p) r.a (r.b ω))
        (s (p (r.b ω-r.a))) r.Y (r.Z ω) (s (p (r.Z ω-r.Y)))) := by
  apply (comparison_rate Q h r.ha r.hb r.hY r.velocity r.inside s).congr
    _ (ae_eq_refl _) (ae_eq_refl _)
  intro t
  filter_upwards [r.rule t] with ω he
  rw [r.mark t,he]

omit [IsTopologicalGroup H] in
theorem Passage.raw :
    Rate μ (fun t ω => (r.b ω-r.a) + (r.fresh t ω - t • r.Y))
      (fun ω => r.b ω-r.a) (fun ω => r.Z ω-r.Y) := by
  have hh := rate_add (Rate.fixed (r.hb.1.sub (.const r.a))) (rate_sub r.velocity (rate_line r.Y))
  simpa only [sub_zero,add_zero,zero_add] using hh

omit [IsProbabilityMeasure μ] in
include h D in
theorem Passage.first (t : ℝ) :
    (fun ω => p ((r.b ω-r.a) + (r.fresh t ω - t • r.Y))) =ᵐ[μ]
      fun ω => p (r.actual t ω-r.ref t) := by
  filter_upwards [r.hb.2,r.inside t,r.rule t] with ω hb hz he
  rw [he,r.mark,delta_add D h r.ha hb (N.smul_mem t r.hY) hz,map_add]

end QINilpotent.PaperI.Powers
