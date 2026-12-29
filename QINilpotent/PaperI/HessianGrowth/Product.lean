module

public import QINilpotent.PaperI.HessianGrowth.Observation

/-! Differentiation on a letter, tested on scalar rows. The product rule uses the same finite basis as the moment estimates. -/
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
variable {F : G → Ω → U} {Z : G → Ω → V} [IsProbabilityMeasure μ]

def Differentiates (μ : Measure Ω) (e : ExpChart G L) (X : L) (f F : G → Ω → U) : Prop :=
  ∀ (l : Dual ℝ U) (x : G), Rate μ (fun t ω => l (f (x * e.exp (t • X)) ω))
    (fun ω => l (f x ω)) (fun ω => l (F x ω))

namespace Differentiates

omit [IsProbabilityMeasure μ] in
theorem scalar {u v : G → Ω → ℝ} (h : Differentiates μ e X u v) (x : G) :
    Rate μ (fun t => u (x * e.exp (t • X))) (u x) (v x) :=
  h LinearMap.id x

omit [IsProbabilityMeasure μ] in
theorem map (h : Differentiates μ e X f F) (P : U →ₗ[ℝ] V) :
    Differentiates μ e X (fun x ω => P (f x ω)) (fun x ω => P (F x ω)) :=
  fun l => h (l.comp P)

theorem fixed (u : U) : Differentiates μ e X (fun _ _ => u) (fun _ _ => (0 : U)) := by
  intro l x
  simp only [map_zero]
  exact Rate.fixed (.const _)

theorem rate_sum {ι : Type*} (s : Finset ι) {x : ι → ℝ → Ω → ℝ} {a b : ι → Ω → ℝ}
    (h : ∀ i, Rate μ (x i) (a i) (b i)) :
    Rate μ (fun t ω => ∑ i ∈ s, x i t ω) (fun ω => ∑ i ∈ s, a i ω)
      (fun ω => ∑ i ∈ s, b i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .fixed (.const _)
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact rate_add (h j) ih

theorem bilinear [FiniteDimensional ℝ U] (h : Differentiates μ e X f F)
    (k : Differentiates μ e X z Z) (P : U →ₗ[ℝ] V →ₗ[ℝ] W) :
    Differentiates μ e X (fun x ω => P (f x ω) (z x ω))
      (fun x ω => P (F x ω) (z x ω) + P (f x ω) (Z x ω)) := by
  intro l x
  let c := finBasis ℝ U
  have he (u : U) (v : V) : l (P u v) = ∑ i, c.coord i u * l (P (c i) v) := by
    conv => lhs; rw [← c.sum_repr u]
    simp only [_root_.map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      Basis.coord_apply,smul_eq_mul]
  have hh := rate_sum Finset.univ fun i =>
    rate_bilinear (h (c.coord i) x) (k (l.comp (P (c i))) x) (LinearMap.mul ℝ ℝ)
  have hm (a b : ℝ) : LinearMap.mul ℝ ℝ a b = a*b := rfl
  simp only [hm,LinearMap.comp_apply,Finset.sum_add_distrib,← he,← map_add] at hh
  exact hh

end Differentiates

end QINilpotent.PaperI.Powers
