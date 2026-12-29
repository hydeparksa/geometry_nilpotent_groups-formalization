module

public import QINilpotent.PaperI.AreaPlane.Axis
public import QINilpotent.PaperI.AreaPhysical.One
public import QINilpotent.PaperI.AreaCritical.Vertical

/-! The vertical restriction. Both letters have a square window because the horizontal derivative vanishes. -/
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

omit [IsTopologicalGroup A] [FiniteDimensional ℝ M] [IsProbabilityMeasure μ] in
include mJ in
theorem axis_into (j : Bool) (hX : Z ∈ N) (g : G) :
    axis H v d j Z g ∈ J := by
  exact (mJ _).mpr (N.smul_mem _ hX)

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]

include H l C mJ P hs h in
theorem PhysicalRow.single (ν : Measure G) [IsHaarMeasure ν] [IsInvInvariant ν]
    [SFinite ν] [ν.IsMulRightInvariant] [IsAddHaarMeasure (ν.map e.exp.symm)]
    (hZ : Z ∈ derived d N) (hp : 1 ≤ s) :
    CompactError σ (pull T (axis H v d true Z))
      (normalised σ s (f ∘ axis H v d true Z)) := by
  let r := axis H v d true Z
  have hm := derived_le C mJ hZ
  have into := axis_into H v mJ true hm
  have hc := axis_cont H v d true Z
  have hf := h.cont hc into
  have t := pullStrong hs hc
  have p := pullSpatial P r
  let vel : Bool → Hilbert μ := fun j => cond j (α Z) 0
  have hv (j : Bool) : Velocity e (pull T r) (i (v j)) (f ∘ r) (vel j) := by
    cases j
    · intro g
      simp only [Function.comp_apply,map_mul,r,axis_step,vel,Bool.cond_false]
      simp [d.zero]
      exact hasDerivAt_const _ _
    exact h.along into hm (fun u => by simp [r,axis_step])
  have hw (j : Bool) : PolyMoments μ (vel j) := by
    cases j
    · exact (Squares.zero (μ := μ)).poly 0
    exact h.moments _ hm
  have old := initial_cost H v l p t (h.additive into) hv hw (u := max a (2*s))
    (fun j => by cases j; exact le_max_left _ _; exact le_max_right _ _)
  obtain ⟨_,_,u⟩ := l.shrinks H v
  apply split_compact (ν := ν) (hs := t) H v p u (show 0 < s by linarith) hf
    (h.additive into) old
  intro j
  cases j
  · refine (l.letter t p false).split _ hf (hv false) (p := 0) (d := 0)
      ⟨hw false,fun _ => HasLine.zero,?_,?_⟩
    · simpa only [Pi.zero_apply,smul_zero] using (Squares.zero (μ := μ))
    simp only [Pi.zero_apply,vel,Bool.cond_false,sub_zero,smul_zero]
    exact Squares.zero
  obtain ⟨p₀,q₀,h₀⟩ := h.window C mJ P hs hZ
  have he := (return_window_iff (e := e) (X := i (v true)) (π := r) (Z := Z)
    (d := d) (fun t => by simp [r,axis_step])).mpr h₀
  obtain ⟨p₁,q₁,h₁⟩ := he.multiple hp
  exact (l.letter t p true).split _ hf (hv true) h₁

end QINilpotent.PaperI.Areas
