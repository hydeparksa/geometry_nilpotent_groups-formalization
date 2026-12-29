module

public import QINilpotent.PaperI.AreaPlane.List

/-! On the commuting pair the vertical increment is the translate of the vertical restriction. The square error has two terms, shifted by the horizontal action and by the full action. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) (v : Basis Bool ℝ V)
    {A M : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {d : ExpChart A M} {J : Subgroup A} {N : Submodule ℝ M}
    {π : G →* A} {Y Z : M}


variable {σ : DyadicLaw G} {a s : ℝ} (l : Letters σ e
    (fun j => i (v j)) (fun j => cond j (2*s) a))
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]
    {T : Action A (Hilbert μ)} {f : A → Hilbert μ} {α : M → Hilbert μ}
    {m : ℕ} (C : CentralFiltration d m) (mJ : d.matches J N)
    (P : Spatial T) (hs : T.Strong) (h : PhysicalRow d T J N f α)
variable (hπ : Continuous π)
    (phys : ∀ j, ∀ t : ℝ, π (e.exp (t • i (v j))) = d.exp (t • cond j Z Y))
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsHaarMeasure ν]
    [IsInvInvariant ν] [SFinite ν] [ν.IsMulRightInvariant]
    [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure (ν.map e.exp.symm)]

include H l mJ P hs h C phys hπ in
set_option maxHeartbeats 800000 in
theorem PhysicalRow.vertical (hY : Y ∈ N) (hZ : Z ∈ derived d N) (comm : d.ad Y Z = 0)
    (hp : 1 ≤ s) :
    Vertical e ν σ (pull T π) (pull T (axis H v d false Y)) (i (v false)) (i (v true)) s
      (f ∘ π) (f ∘ axis H v d false Y) (α Y) (α Z) := by
  let r := axis H v d false Y
  let u := axis H v d true Z
  have cr := axis_cont H v d false Y
  have hz := derived_le C mJ hZ
  have inside (j : Bool) : cond j Z Y ∈ N := by cases j; exact hY; exact hz
  have inside' (j : Bool) : (if j = false then Y else 0) ∈ N := by
    split; exact hY; exact N.zero_mem
  have rg := h.list_regular H v l mJ P hs hπ phys inside
  have rr := h.list_regular H v l mJ P hs cr (axis_step H v d false Y) inside'
  have ir := axis_into H v mJ false hY
  have iu := axis_into H v mJ true hz
  have io := Powers.hom_in H v phys mJ inside
  have we := h.single H v l C mJ P hs ν hZ hp
  have eq (g : G) : (f ∘ π - f ∘ r) g = T.T (r g) (f (u g)) := by
    rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply,axes H v C.smooth comm phys,
      h.add _ (ir g) _ (iu g),add_sub_cancel_left]
  refine ⟨rg,rr,by simp,h.along io hY (phys false),h.along io hz (phys true),
    h.along ir hY (fun t => by simp [axis_step]),?_,?_,?_,h.moments _ hY,h.moments _ hz,?_,?_⟩
  · intro g t
    simp [map_mul,axis_step,d.zero]
  · intro g t
    change T.T (r _) _ = T.T (r g) _
    simp [r,map_mul,axis_step,d.zero]
  · intro n g t w
    exact congrArg f (scaled_order v l phys C.smooth comm n g t w)
  · intro B hB
    refine ((we.cost (pullSpatial P u) _ hB).shift (pullSpatial P r)
      (fun n g => σ.act n g)).congr (fun n g _ => ?_)
    exact (eq (σ.act n g)).symm
  obtain ⟨D,q,t⟩ := l.shrinks H v
  apply we.shift (pullSpatial P π) t (stratifiedLaw H) (pullStrong hs hπ)
    (pullSpatial P r) (pullStrong hs cr)
  · intro g x
    change T.T (r g) (T.T (u g) x) = T.T (π g) x
    rw [axes H v C.smooth comm phys,T.mul]
  · intro n
    exact ((rg n).sub (rr n)).smul (continuous_const (y := ((2^n:ℝ)^s)⁻¹))
  intro n g
  change ((2^n:ℝ)^s)⁻¹ • (f ∘ π - f ∘ r) _ =
    T.T (r _) (((2^n:ℝ)^s)⁻¹ • f (u _))
  rw [eq,map_smul]

end QINilpotent.PaperI.Areas
