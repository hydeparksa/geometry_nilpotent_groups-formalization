module

public import QINilpotent.PaperI.HessianFields.Fields

/-! Finite-dimensional products and polynomial images preserve joint moment continuity. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

variable {Ω G U V W : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace G] [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {f g : G → Ω → U} {h : G → Ω → V}

namespace Varies

variable [IsProbabilityMeasure μ]

theorem pair (a : Varies μ f) (b : Varies μ h) :
    Varies μ (fun x ω => (f x ω,h x ω)) := by
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using
    (a.map (LinearMap.inl ℝ U V)).add (b.map (LinearMap.inr ℝ U V))

theorem sum {ι : Type*} (s : Finset ι) {x : ι → G → Ω → U}
    (a : ∀ i ∈ s, Varies μ (x i)) : Varies μ (fun t ω => ∑ i ∈ s, x i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .fixed _
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a _ (Finset.mem_insert_self _ _)).add (ih fun i hi => a _ (Finset.mem_insert_of_mem hi))

theorem bilinear [FiniteDimensional ℝ U] (a : Varies μ f) (b : Varies μ h)
    (A : U →ₗ[ℝ] V →ₗ[ℝ] W) : Varies μ (fun x ω => A (f x ω) (h x ω)) := by
  let c := finBasis ℝ U
  have he (u : U) (v : V) : A u v = ∑ i, c.coord i u • A (c i) v := by
    conv => lhs; rw [← c.sum_repr u]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Basis.coord_apply]
  exact (sum Finset.univ (fun i _ =>
    (a.map (c.coord i)).smul (b.map (A (c i))))).congr
      fun _ => Eventually.of_forall fun _ => (he _ _).symm

theorem poly (a : Varies μ f) {A : U → V} (hA : PolynomialMap A) :
    Varies μ (fun x ω => A (f x ω)) := by
  induction hA with
  | const v => exact .fixed _
  | add _ _ u w => exact u.add w
  | factor l _ u => exact (a.map l).smul u

theorem scalar (a : Varies μ f) (r : ℝ) : Varies μ (fun x ω => r • f x ω) :=
  (Varies.fixed r).smul a

end Varies

end QINilpotent.PaperI.Powers
