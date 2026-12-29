module

public import QINilpotent.PaperI.TransportList.Potential

/-! An equal-length list on the whole inner subspace controls every prescribed row power. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)} {J : Subgroup G} [J.Normal]
    {X Y : L} (P : Spatial S) (strong : S.Strong) (law : smoothLaw e)
variable {U : Type*} [AddCommGroup U] [Module ℝ U]
    {x y z : Values U (Hilbert μ)} {B : U →ₗ[ℝ] Dual ℝ U}
variable [FiniteDimensional ℝ U] {r : Coeff e U} {R : Parallel e r.rows}
    {F : L →ₗ[ℝ] Values U (Hilbert μ)}
    {D : Submodule ℝ L}
open Transfer

variable {A M ι : Type*} [Group A] [MetricSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart A M} {δ : Dilations A} {i : D →ₗ[ℝ] M} {c : ℕ}
    (H : Stratified d δ i c) [Fintype ι] (v : Basis ι ℝ D)
    {σ : DyadicLaw A} (letters : Letters σ d i (fun _ => 1))
    {π : A →* G} (hc : Continuous π)
    (phys : ∀ Y : D, ∀ t : ℝ, π (d.exp (t • i Y)) = e.exp (t • (Y : L)))

namespace InnerData

variable (h : InnerData R S F J D)
include h H v phys

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ U] [J.Normal] [FiniteDimensional ℝ L] in
theorem into (x : A) : π x ∈ J :=
  Powers.hom_in H v (X := fun j => (v j : L)) (fun j => phys (v j))
    h.group (fun j => (v j).property) x

include strong

omit [IsProbabilityMeasure μ] [J.Normal] [FiniteDimensional ℝ L] in
theorem functions (l : Dual ℝ U) :
    (fun x => R.forward strong F (π x) l) = scalar e S F l ∘ π :=
  funext fun x => h.restrict (h.into H v phys x) l

include hc

omit [IsProbabilityMeasure μ] [J.Normal] in
theorem continuous (l : Dual ℝ U) :
    Continuous (fun x => R.forward strong F (π x) l) := by
  rw [h.functions strong H v phys]
  exact (integral_continuous strong).comp hc

include P letters

omit [J.Normal] in
theorem box (l : Dual ℝ U) {a : ℝ}
    (rays : ∀ Y ∈ D, RayPower e (fun x p => size p (scalar e S F l x)) Y a) :
    BoxCost a (sample σ (fun x => R.forward strong F (π x) l)) := by
  have ha : Letters σ d (fun j => i (v j)) (fun _ => 1) :=
    ⟨fun _ => by norm_num, fun n j => letters.scale n (v j)⟩
  let _ : LocallyCompactSpace A := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  rw [h.functions strong H v phys]
  refine Powers.box_of_rays H v ha (pullSpatial P π) (h.additive (h.into H v phys) l)
    (scalar_regular P strong h.good hc l) fun j => ⟨a,(one_mul _).le,?_⟩
  simpa only [RayPower,Function.comp_apply,phys] using rays _ (v j).property

end InnerData

end QINilpotent.PaperI.Transport
