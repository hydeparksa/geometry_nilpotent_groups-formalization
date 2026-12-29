module

public import QINilpotent.PaperII.RowCriterion.Regular

/-! A transverse image plane determines the graph coordinates and
makes the projected map regular. The identity used for each row holds
on a single set of full measure. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {F : G → G} {g : G → E} {u : G → d.Parameters} {s : Set G}
    {S : Finset d.indices}
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

open Orbit

theorem transverse (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (l : LocallyLipschitz F) (p : LocallyLipschitz g)
    (t : ∀ x, proj d 0 (g x) = H.horizontal.p (F x))
    (h : ∀ᵐ x ∂μ, LinearMap.range (diff e i g x) ∈ orbit J (d.row 0) ∧
      Transverse (d.row 0) (LinearMap.range (diff e i g x))) :
    ∃ u, Problem d H μ F g u := by
  classical
  let r (x : G) := ∃ v, d.plane v = LinearMap.range (diff e i g x)
  let u := fun x => if q : r x then q.choose else 0
  have b := block H μ l p t
  refine ⟨u,p,l,?_,t,?_⟩
  · filter_upwards [h,b,H.ae_pansu μ l] with x m n a
    apply regular H l a
    intro w
    obtain ⟨⟨_,v,rfl⟩,q⟩ := m.2.surjective w
    exact ⟨v,by rw [← n]; exact q⟩
  · filter_upwards [h,b] with x m n v
    have a : r x := (d.coordinates.mp m).exists
    have q : d.plane (u x) = LinearMap.range (diff e i g x) := by
      rw [show u x = a.choose by simp [u,a]]
      exact a.choose_spec
    have j : diff e i g x v ∈ d.plane (u x) := by rw [q]; exact LinearMap.mem_range_self _ _
    rw [← n,LinearMap.comp_apply]
    have w : d.graph (u x) ((proj d 0 (diff e i g x v)).val) = d.graph (u x) (diff e i g x v) := by
      let y := diff e i g x v
      change d.graph (u x) ((d.row 0).starProjection y) = d.graph (u x) y
      exact congrArg (fun z => (NormedSpace.exp (d.total (u x)) : E →L[ℝ] E) z)
        (Submodule.starProjection_eq_self_iff.mpr ((d.row 0).starProjection_apply_mem y))
    exact (w.trans (d.on_plane _ j)).symm

end QINilpotent.PaperII.RowCriterion
