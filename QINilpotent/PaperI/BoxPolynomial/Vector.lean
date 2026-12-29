module

public import QINilpotent.PaperI.BoxPolynomial.Killed

/-! Assemble the linear forms given by the scalar argument using a basis of the horizontal target. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ]
variable {ρ K : ℝ} {n : ℕ}
variable [FiniteDimensional ℝ V] {u : G → V} (hu : Continuous u)

theorem vector_linear (hp : 0 < ρ)
    (bound : ∀ (j : ℕ) {y : G}, dist 1 y ≤ ρ*8^j → ‖u y‖ ≤ K*32^j)
    (base : u 1 = 0)
    (kill : ∀ p : Dual ℝ V, killed (horizontal (stratifiedLaw H) univ i) n
      (regular μ e univ (coordinates hu p))) :
    ∃ A : V →ₗ[ℝ] V, ∀ y, u y = A (H.horizontal.p y) := by
  have scalar (p : Dual ℝ V) : ∃ a : V →ₗ[ℝ] ℝ, ∀ y, p (u y) = a (H.horizontal.p y) := by
    refine killed_linear H μ (coordinates hu p) hp (K := ‖p.toContinuousLinearMap‖*K)
      ?_ ?_ (kill p)
    · intro j y hy
      exact (p.toContinuousLinearMap.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        (bound j hy) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
    · change p (u 1) = _
      rw [base,map_zero]
  let b := finBasis ℝ V
  choose a ha using scalar
  refine ⟨∑ j, (a (b.coord j)).smulRight (b j),fun y => ?_⟩
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply,← ha]
  exact (b.sum_repr (u y)).symm

end QINilpotent.PaperI.Geometry
