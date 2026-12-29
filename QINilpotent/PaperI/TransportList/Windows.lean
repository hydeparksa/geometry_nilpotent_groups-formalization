module

public import QINilpotent.PaperI.TransportList.Bound

/-! On the free marked list, a single mass-one test supplies all the conditional windows. -/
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


include P strong letters hc

omit [J.Normal] in
theorem windows_of_test [MeasurableSpace A] [BorelSpace A]
    (ν : Measure A) [IsHaarMeasure ν] [IsInvInvariant ν]
    (φ : Kernel d) (mass : (∫ x, φ.val x ∂ν) = 1) :
    ∃ u, ∀ Y ∈ D, Windows e S Y (F Y) (costOf e S J F) u := by
  let V (x : A) := R.forward strong F (π x)
  have f (l : Dual ℝ U) : Continuous (fun x => V x l) :=
    h.continuous strong H v hc phys l
  let u := average ν σ φ f
  have wu (n : ℕ) : Well (u n) := by
    intro l
    have old := h.box P strong H v letters hc phys l
      (fun X _ => scalar_ray P strong h.good l X)
    exact (potential_charge ν σ φ (f l) old).good n
  refine ⟨u,fun Y hy => ⟨h.good Y,wu,fun l a ha cost => ?_⟩⟩
  have old := h.box P strong H v letters hc phys l
    (fun _ hx => PowerOn.ray h.group hx ha cost)
  refine ⟨h.good Y l,potential_charge ν σ φ (f l) old,?_⟩
  let Y' : D := ⟨Y,hy⟩
  have add : Scaling.Additive (pull S π) (fun x => V x l) := by
    rw [show (fun x => V x l) = scalar e S F l ∘ π from h.functions strong H v phys l]
    exact h.additive (h.into H v phys) l
  have vel : HasDerivAt (fun t : ℝ => V (d.exp (t • i Y')) l) (F Y l) 0 := by
    simp only [V,phys]
    exact R.derivative strong F Y l
  obtain ⟨b,hb,der⟩ := error_charge ν σ φ letters H.smooth (f l) add old mass Y' vel
  refine ⟨b,hb,fun n => ?_⟩
  have r := der n
  simp only [Returns.Generator,pull,MonoidHom.comp_apply,phys] at r
  exact r

end InnerData

end QINilpotent.PaperI.Transport
