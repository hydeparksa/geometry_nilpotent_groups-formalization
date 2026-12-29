module

public import QINilpotent.PaperII.ShortUpper.Derivative

/-! The relative displacement has linear metric growth, hence the coordinate in layer j has cost j. -/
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

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem relative_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ R : ℝ, 1 ≤ R → dist x 1 ≤ R →
    dist ((P.incl (P.F x))⁻¹ * P.f x) 1 ≤ C * R := by
  obtain ⟨_,u⟩ := P.global
  obtain ⟨_,v⟩ := RowCriterion.lip Q H P.inclusion
  obtain ⟨a,p⟩ := P.lipschitz
  obtain ⟨b,q⟩ : ∃ b, LipschitzWith b (P.incl ∘ P.F) := ⟨_,v.comp u⟩
  let r := dist (P.f 1) (P.incl (P.F 1))
  have hr : 0 ≤ r := dist_nonneg
  refine ⟨a+b+r,by positivity,fun x R t h => ?_⟩
  rw [← dist_mul_left (P.incl (P.F x)),mul_inv_cancel_left,mul_one]
  calc
    _ ≤ dist (P.f x) (P.f 1) + r + dist (P.incl (P.F 1)) (P.incl (P.F x)) :=
      (dist_triangle _ (P.incl (P.F 1)) _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ ≤ a * R + r * R + b * R := by
      refine add_le_add (add_le_add ((p.dist_le_mul x 1).trans (by gcongr))
        (le_mul_of_one_le_right hr t)) ?_
      rw [dist_comm]
      exact (q.dist_le_mul x 1).trans (by gcongr)
    _ = _ := by ring

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem letter_cost (l : ℕ) (u : M →ₗ[ℝ] ℂ) : Cost (l+1) (letter Q P.w l u) := by
  let m (y : N) := u (Q.layer l (e'.exp.symm y))
  have cm : Continuous m :=
    (u.comp (Q.layer l)).continuous_of_finiteDimensional.comp e'.exp.symm.continuous
  have sm (r : ℝ) (hr : 0 < r) (y : N) : m (D'.δ r y) = (r^(l+1)) • m y := by
    dsimp only [m]
    rw [log_scale hr,Q.layer_scale _ hr,map_smul]
  obtain ⟨A,b⟩ := homogeneous_bound cm (by simp [m,← e'.zero]) sm
  obtain ⟨C,c,w⟩ := P.relative_growth
  refine ⟨A * C^(l+1),by positivity,fun x R h t => ?_⟩
  rw [mul_assoc,← mul_pow]
  exact (b _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (w x R h t) _) A.coe_nonneg)

omit [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G] in
theorem upper_cost {n : ℕ} {f : G → ℂ} (h : Upper Q P.w n f) : Cost n f := by
  induction h with
  | one => exact Cost.bounded (fun _ => (norm_one (α := ℂ)).le)
  | cons l u _ ih => exact (P.letter_cost l u).mul ih

end Projected

end QINilpotent.PaperII.Short
