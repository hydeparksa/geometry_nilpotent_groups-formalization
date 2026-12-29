module

public import QINilpotent.PaperII.ShortUpper.Growth

/-! Arbitrary functions of the horizontal readings multiply the moments. The difference made by inserting the true graph parameter instead of zero has vanishing signed mass. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Flow Variation MatrixGroup Orbit RowCriterion
open Complex
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {J : Subgroup (V ≃ₗ[ℝ] V)}
    {T : Submodule ℝ (V →L[ℝ] V)} {d : Loss.System J T W}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {Q : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    (P : Projected d H Q μ)
    {σ : ℂ →L[ℝ] d.row 0} {x y : G}
namespace Projected

theorem coefficient_vanish (A : PrincipalPlane d e i σ) (φ : V × d.Parameters → ℂ) :
    Controlled H μ P.F σ (P.observation σ) (fun _ => True)
      (fun x => φ (P.features x) - φ (P.g x,0)) := by
  filter_upwards [(P.all_area A.single).avoid ((P.signal_ae A).mono fun _ q _ => q)] with y h
  constructor
  · intro x fx u
    rw [features,P.parameters_zero A (h x (mem_univ _) fx) (fun r => u r trivial),sub_self]
  intro x z fx fz a t
  rw [features,features,P.observation_level A a,
    P.parameters_equal A (h x (mem_univ _) fx) (h z (mem_univ _) fz) t]

theorem coefficient_moment (A : PrincipalPlane d e i σ) {n : ℕ} {f : G → ℂ}
    (b : Readings μ e i D P.F σ n f (P.observation σ) (fun _ => True))
    (φ : V × d.Parameters → ℂ) :
    PolynomialWeight μ e i D P.F σ n (fun x => f x * φ (P.features x)) := by
  have t := P.rows A
  have v := b.cancel t.area t.flat t.splits t.lip (P.coefficient_vanish A φ)
  have q := b.read t.area (f := fun x => φ (P.g x,0)) (fun _ _ h => by rw [P.observation_level A h])
  refine PlanePoly.congr q ?_
  have eq := t.area.mass_split (b := fun x => f x * φ (P.features x))
    (f := fun x => f x * φ (P.g x,0))
    (g := fun x => f x * (φ (P.features x) - φ (P.g x,0))) (ae_of_all _ fun _ => by ring)
  filter_upwards [eq,v] with x p s
  rw [p,Pi.add_apply,s,Pi.zero_apply,add_zero]

theorem coefficient_readings (A : PrincipalPlane d e i σ) {n : ℕ} {f : G → ℂ}
    (b : Readings μ e i D P.F σ n f (P.observation σ) (fun _ => True))
    (φ : V × d.Parameters → ℂ) :
    Readings μ e i D P.F σ n (fun x => f x * φ (P.features x))
      (P.observation σ) (fun _ => True) := by
  intro l t
  have q : Readings μ e i D P.F σ n (fun x => f x * mon (P.observation σ) l x)
      (P.observation σ) (fun _ => True) := by
    intro k s
    simp only [mul_assoc]
    exact b.read (P.all_area A.single)
      (f := fun x => mon (P.observation σ) l x * mon (P.observation σ) k x)
      (fun _ _ h => by rw [h.mon_eq l t,h.mon_eq k s])
  simp only [mul_right_comm (f _) (φ _)]
  exact P.coefficient_moment A q φ

end Projected

end QINilpotent.PaperII.Short
