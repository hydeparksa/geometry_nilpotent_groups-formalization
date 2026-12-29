module

public import QINilpotent.PaperI.ExteriorWindow.Signal

/-! Both conclusions of positive return on the exterior letter. The
ray estimate uses all shorter segments, including negative time. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Exterior
open Cuts Mark Scaling Areas Transfer Geometry
open scoped RealInnerProductSpace
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} {c : ℕ} (C : CentralFiltration e c)
variable (h : Signal e S α)
namespace Signal
variable {H W : Type*} [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {d : ExpChart H W} {σ : DyadicLaw H} {π : H →* G} (hπ : Continuous π)
    {Q : W} {Y : L} {a : ℝ} (y : Corresponds d σ π e Q Y a)
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : E →ₗ[ℝ] W} {δ : Dilations H} {c' : ℕ} (T : Stratified d δ l c')
    [Fintype ι] (v : Basis ι ℝ E) {X : ι → L} {w : ι → ℝ}
    (list : Letters σ d (fun j => l (v j)) w)
    (phys : ∀ j, ∀ t : ℝ, π (d.exp (t • l (v j))) = e.exp (t • X j))
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsHaarMeasure ν]
    [ν.IsMulRightInvariant] [ν.IsInvInvariant] [MeasurableSpace W] [BorelSpace W]
    (hν : IsAddHaarMeasure (ν.map d.exp.symm))

structure Result (e : ExpChart G L) (S : Action G (Hilbert μ)) (α : L →ₗ[ℝ] Hilbert μ)
    (Y : L) (a : ℝ) : Prop where
  power : RayPower e (fun x p => size p (Scalar.integral e S α x)) Y (1/a)
  window : ∃ p q, ReturnWindow e S Y a 1 (α Y) p q

include h hπ C T list phys

omit [MeasurableSpace H] [BorelSpace H] [MeasurableSpace W] [BorelSpace W] in
theorem rough :
    ∃ r : ℝ, BoxCost r (sample σ (Scalar.integral e S α ∘ π)) := by
  have : LocallyCompactSpace H := d.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨r,hr⟩ := (Set.finite_range w).bddAbove
  refine ⟨r,Powers.box_of_rays T v list (pullSpatial h.P π)
    (h.along C π) (h.regular_on hπ) ?_⟩
  intro j
  refine ⟨1,by rw [mul_one]; exact hr (mem_range_self j),?_⟩
  simpa only [RayPower,Function.comp_apply,phys] using h.raw (X j)

include hν

theorem return_on
    (hi : High (Square μ) (ν.map d.exp.symm) (atHeight 1
      (sampled d ν σ (Scalar.integral e S α ∘ π) (h.cont.comp hπ))))
    (j : ι) (hj : 1 < w j) : Result e S α (X j) (w j) := by
  obtain ⟨r,box⟩ := h.rough C hπ T v list phys
  have vel (k : ι) := scalar_on_list (phys k) C h.strong h.closed
  have red (k : ι) :=
    h.fixed C (show Corresponds d σ π e (l (v k)) (X k) (w k) from
      ⟨phys k,fun n => list.natural n _⟩)
  have f := (Returns.power hν T v list (h.cont.comp hπ) (h.along C π) box vel red
    (pullStrong h.strong hπ) (pullSpatial h.P π) zero_lt_one (Powers.high_bounded hi) j hj).1
  obtain ⟨p,hp⟩ := Returns.windows hν T v list (h.cont.comp hπ) (h.along C π) box vel red
    (fun k => h.moments _) zero_lt_one hi
  obtain ⟨q,hq⟩ := hp j hj
  refine ⟨?_,p,q,hq.velocity,?_,hq.primitive,hq.residual⟩
  · simpa only [RayPower,Function.comp_apply,phys] using f
  intro n
  have he := hq.derivative n
  change HasDerivAt (fun t : ℝ => S.T (π (d.exp (t • l (v j)))) (p n)) (q n) 0 at he
  simp only [phys] at he
  exact he

end Signal

end Exterior

end QINilpotent.PaperI
