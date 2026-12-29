module

public import QINilpotent.PaperII.Gradient.Reduction

/-! The analytic part of the projected gradient inequality. The
constant is chosen before the input vectors. All that is needed from
the differential system is the identity between short-scale averages. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module MeasureTheory Measure Weak Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

namespace OrthogonalAction

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ρ : OrthogonalAction G E)
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [IsTopologicalGroup G] [IsInvInvariant μ] [SecondCountableTopology G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Dilations G} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
variable {τ : Type*} [Fintype τ] {u w : E} {W : τ → E} {φ : Kernel e} {ψ : τ → Kernel e}
variable [IsMulRightInvariant μ]

theorem sum_bound (x : V) (ψ : τ → Kernel e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : τ → E) (s : Finset ℤ),
    ‖∑ j ∈ s, ∑ b, (ρ.dyadic D j).average μ (diff (stratifiedLaw H) (i x) (ψ b)) (W b)‖ ≤
      C * ‖W‖ := by
  choose K pos bd using fun b => ρ.differential_bound μ H (ψ b) (i x)
  refine ⟨∑ b, K b,Finset.sum_nonneg fun b _ => zero_le_one.trans (pos b),fun W s => ?_⟩
  rw [Finset.sum_comm,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  let T (j : ℤ) := (ρ.dyadic D j).average μ (diff (stratifiedLaw H) (i x) (ψ b))
  have eq : (∑ j ∈ s, T j) (W b) = ∑ j ∈ s, T j (W b) :=
    _root_.map_sum (ContinuousLinearMap.apply ℝ E (W b)) T s
  rw [← eq]
  exact ((∑ j ∈ s, T j).le_opNorm _).trans
    (mul_le_mul (bd b s) (norm_le_pi_norm W b) (norm_nonneg _) (zero_le_one.trans (pos b)))

include H in
theorem estimate [MeasurableSpace L] [BorelSpace L] (x : V)
    (mass : (∫ g, φ.val g ∂μ) = 1) (ψ : τ → Kernel e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u w : E) (W : τ → E), ρ.OrbitDeriv e (i x) u w →
      ρ.Reduces μ D (piece D φ) u ψ W → ‖w‖ ≤ C * ‖W‖ := by
  obtain ⟨C,pos,bd⟩ := ρ.sum_bound μ H x ψ
  refine ⟨C,pos,fun u w W hw h => ?_⟩
  have large := ρ.coarse μ D (diff (stratifiedLaw H) (i x) φ) u
  refine hw.closed_bound (ρ.approximate μ D mass u)
    (fun n => ρ.dyadic_deriv μ H x φ u (-n)) ?_
  apply telescope_bound (f := ρ.blockDerivative μ H x φ u) large
  intro s
  simp_rw [h.step ρ μ H x]
  exact bd W s

end OrthogonalAction
end QINilpotent.PaperII
