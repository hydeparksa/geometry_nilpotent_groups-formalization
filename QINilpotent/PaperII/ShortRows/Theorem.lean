module

public import QINilpotent.PaperII.ShortRows.Cancel
public import QINilpotent.PaperII.ShortRows.Order

/-! The triangular moment induction in the horizontal variables. Differentiating a letter only involves earlier parameters, so the corresponding term cancels, including at a level whose own mass vanishes. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Admissible Stratified Graph Area Complex
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {ι : Type*} {a : ι → G → ℂ} {p : ι → Prop} {b f g : G → ℂ}
    {y x : G} {h : AreaMap H μ F univ}

structure TriangularRows (H : Stratified e D i c) (μ : Measure G) (F : G → G)
    (T : ℂ →L[ℝ] V) (a : ι → G → ℂ) (r : ι → ℕ) : Prop where
  area : AreaMap H μ F univ
  global : ∃ K : ℝ≥0, LipschitzWith K F
  flat : Flat e i T
  splits : Splits T
  lip : ∀ j, LocallyLipschitz (a j)
  bounded : ∀ j, Cost 0 (a j)
  triangular : ∀ j, Controlled H μ F T a (fun k => r k < r j) (twist H F T (a j))

theorem TriangularRows.moments [Countable ι] {r : ι → ℕ}
    (d : TriangularRows H μ F T a r) (l : LocallyLipschitz b)
    (c : Cost n b) (t : Readings μ e i D F T k (twist H F T b) a (fun _ => True)) :
    Readings μ e i D F T (H.dimension+n+1) b a (fun _ => True) := by
  obtain ⟨K,L⟩ := d.global
  intro w _
  refine induction_rows (P := fun w => PolynomialWeight μ e i D F T (H.dimension+n+1)
    (fun x => b x * mon a w x)) r ?_ w
  intro m ih
  have v := c.mul (cost_mon d.bounded m)
  refine d.area.differentiated (Law.all H μ d.area.lip) d.flat L (lip_mul l (lip_mon d.lip m))
    v (k := k) ?_
  refine d.area.drop_word m d.lip l ?_ (t m (by simp))
  intro u j v eq
  have q : Readings μ e i D F T (H.dimension+n+1) (fun x => b x * mon a (u++v) x) a
      (fun i => r i < r j) := by
    intro w h
    simpa only [mon_append,mul_assoc] using ih u j v eq w h
  exact q.cancel d.area d.flat d.splits d.lip (d.triangular j)

end QINilpotent.PaperII.Short
