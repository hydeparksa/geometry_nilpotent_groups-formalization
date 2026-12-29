module

public import QINilpotent.PaperII.ShortUpper.Coefficients

/-! The outer induction on the weight of the upper monomial. The polynomial order is independent of the number and order of all horizontal readings. -/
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

theorem expansion_readings (A : PrincipalPlane d e i σ) {n k : ℕ} {f : G → ℂ}
    (b : Expansion Q P.w P.features μ n f)
    (ih : ∀ l ≤ n, ∀ {g}, Upper Q P.w l g →
      Readings μ e i D P.F σ k g (P.observation σ) (fun _ => True)) :
    Readings μ e i D P.F σ k f (P.observation σ) (fun _ => True) := by
  induction b with
  | atom h t φ => exact P.coefficient_readings A (ih _ h t) φ
  | add _ _ p q =>
    intro l t
    simp only [add_mul]
    exact (p l t).add (P.all_area A.single) (q l t)
  | congr _ h t =>
    intro l r
    exact (t l r).congr (P.all_area A.single) (h.mul EventuallyEq.rfl)

theorem all_moments (A : PrincipalPlane d e i σ) {n k : ℕ} {f : G → ℂ}
    (b : Upper Q P.w n f) (s : n ≤ k) :
    Readings μ e i D P.F σ (H.dimension+k+1) f (P.observation σ) (fun _ => True) := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    have c : Cost k f := by
      obtain ⟨C,p,q⟩ := P.upper_cost b
      exact ⟨C,p,fun x R t h => (q x R t h).trans (by gcongr)⟩
    refine (P.rows A).moments (P.upper_lip b) c (k := H.dimension+k+1) ?_
    rcases P.twist_upper A b with z | ⟨m,h,u⟩
    · intro l _
      refine (PolynomialWeight.zero μ e i D P.F σ _).congr (P.all_area A.single) ?_
      filter_upwards [z] with x q
      rw [q,Pi.zero_apply,zero_mul]
    · exact P.expansion_readings A u (fun l t _ p => ih l (by omega) p (by omega))

end Projected

end QINilpotent.PaperII.Short
